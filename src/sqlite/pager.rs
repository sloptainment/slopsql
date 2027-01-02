//! Pages: locks, recovery, the journal, and which pages are free.
use super::btree::Node;
use super::lock::{Level, Lock};
use super::{corrupt, Error, Res};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, Instant};

pub const MAGIC: &[u8; 16] = b"SQLite format 3\0";
const JOURNAL: [u8; 8] = [0xd9, 0xd5, 0x05, 0xf9, 0x20, 0xa1, 0x63, 0xd7];
/// The page at this offset is never used: the locks are there.
const LOCK_BYTE: u64 = 0x4000_0000;

pub(super) fn be(b: &[u8], at: usize) -> u32 { u32::from_be_bytes(b[at..at + 4].try_into().expect("4 bytes")) }
pub(super) fn put(b: &mut [u8], at: usize, v: u32) { b[at..at + 4].copy_from_slice(&v.to_be_bytes()) }

fn read_at(f: &fs::File, b: &mut [u8], at: u64) -> std::io::Result<()> { #[cfg(unix)] { std::os::unix::fs::FileExt::read_exact_at(f, b, at) } #[cfg(not(unix))] { let _ = (f, b, at); Err(ErrorKind::Unsupported.into()) } }
fn write_at(f: &fs::File, b: &[u8], at: u64) -> std::io::Result<()> { #[cfg(unix)] { std::os::unix::fs::FileExt::write_all_at(f, b, at) } #[cfg(not(unix))] { let _ = (f, b, at); Err(ErrorKind::Unsupported.into()) } }

/// A connection to a SQLite database file.
pub struct File {
    /// `None` for a database that is only in memory
    disk: Option<fs::File>,
    path: PathBuf,
    lock: Lock,
    /// how long to wait for other connections
    pub patience: Duration,
    /// the first 100 bytes of the file, as this transaction sees them
    pub(super) head: [u8; 100],
    pub(super) size: usize,
    /// bytes of each page that are used
    pub(super) room: usize,
    pub(super) count: u32,
    /// pages when the transaction began
    was: u32,
    /// b-tree pages read or changed
    pub(super) nodes: HashMap<u32, Rc<Node>, std::hash::BuildHasherDefault<crate::earley::Fx>>,
    pub(super) touched: BTreeSet<u32>,
    /// other pages that changed: overflow, free list, pointer map
    pub(super) plain: BTreeMap<u32, Vec<u8>>,
    /// pages freed in this transaction
    pub(super) freed: BTreeSet<u32>,
    writing: bool,
    /// for a database in memory, which has no locks
    reading: bool,
    /// counts the times that cached pages were dropped
    pub epoch: u64,
    seen: Option<[u8; 100]>,
    /// page size for a new database
    fresh: usize,
}

/// A database at some moment.
pub struct Snapshot { nodes: HashMap<u32, Rc<Node>, std::hash::BuildHasherDefault<crate::earley::Fx>>, touched: BTreeSet<u32>, plain: BTreeMap<u32, Vec<u8>>, freed: BTreeSet<u32>, head: [u8; 100], count: u32, writing: bool, size: (usize, usize) }

impl File {
    /// Opens a database, or starts one if the file is missing or empty.
    pub fn open(path: impl AsRef<Path>) -> Res<File> {
        let path = path.as_ref().to_path_buf();
        let file = fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(&path)?;
        Ok(File::with(Some(file), path))
    }
    /// A database that lives as long as this does.
    pub fn memory() -> File { File::with(None, PathBuf::new()) }
    fn with(disk: Option<fs::File>, path: PathBuf) -> File {
        File { disk, path, lock: Lock::new(), patience: Duration::from_secs(5), head: [0; 100], size: 4096, room: 4096, count: 0, was: 0, nodes: HashMap::default(), touched: BTreeSet::new(), plain: BTreeMap::new(), freed: BTreeSet::new(), writing: false, reading: false, epoch: 0, seen: None, fresh: 4096 }
    }
    /// Is this the start of a SQLite database?
    pub fn is(path: impl AsRef<Path>) -> bool {
        let mut b = [0; 16];
        fs::File::open(path).is_ok_and(|f| std::io::Read::take(f, 16).read_exact_into(&mut b)) && b == *MAGIC
    }
    fn disk(&self) -> &fs::File { self.disk.as_ref().expect("only called for files") }
    pub fn in_memory(&self) -> bool { self.disk.is_none() }
    pub fn path(&self) -> &Path { &self.path }
    fn beside(&self, end: &str) -> PathBuf { let mut p = self.path.clone().into_os_string(); p.push(end); p.into() }
    fn wait(&mut self, to: Level) -> Res<()> {
        let start = Instant::now();
        while !self.lock.up(self.disk.as_ref().expect("a file"), to)? {
            if start.elapsed() >= self.patience { return Err(Error::Busy) }
            std::thread::sleep(Duration::from_millis(2));
        }
        Ok(())
    }
    pub fn in_read(&self) -> bool { self.reading || self.lock.level() > Level::None }
    pub fn in_write(&self) -> bool { self.writing }

    /// Starts to read: until `end`, nobody else can change the file.
    pub fn begin_read(&mut self) -> Res<()> {
        if self.in_read() { return Ok(()) }
        if self.disk.is_none() { self.reading = true; return Ok(()) }
        self.wait(Level::Shared)?;
        let r = self.recover().and_then(|_| self.look());
        if r.is_err() { self.lock.down(self.disk.as_ref().expect("a file"), Level::None)? }
        r
    }
    /// Starts to write: others can still read until the commit.
    pub fn begin_write(&mut self) -> Res<()> {
        if self.writing { return Ok(()) }
        let fresh = !self.in_read();
        self.begin_read()?;
        let r = self.start_write();
        if r.is_err() && fresh { self.lock.down(self.disk.as_ref().expect("a file"), Level::None)? }
        r
    }
    fn start_write(&mut self) -> Res<()> {
        if self.disk.is_some() && self.lock.level() < Level::Reserved {
            // somebody writing now will want this lock to go, so do not wait while holding it
            if !self.lock.up(self.disk.as_ref().expect("a file"), Level::Reserved)? { return Err(Error::Busy) }
        }
        if self.count > 0 && self.head[18] > 2 { self.lock.down(self.disk.as_ref().expect("a file"), Level::Shared)?; return Err(Error::Unsupported("writing a file made by a newer SQLite")) }
        if self.count > 0 && be(&self.head, 56) > 1 { self.lock.down(self.disk.as_ref().expect("a file"), Level::Shared)?; return Err(Error::Unsupported("writing a UTF-16 database")) }
        self.writing = true;
        self.was = self.count;
        if self.count == 0 {
            self.head[..16].copy_from_slice(MAGIC);
            self.head[16..24].copy_from_slice(&[(self.fresh >> 8) as u8, (self.fresh >> 16) as u8, 1, 1, 0, 64, 32, 32]);
            put(&mut self.head, 44, 4);
            put(&mut self.head, 56, 1);
            (self.size, self.room, self.count) = (self.fresh, self.fresh, 1);
            self.nodes.insert(1, Rc::new(Node::empty(true, true)));
            self.touched.insert(1);
        }
        Ok(())
    }
    /// Ends reading, giving up changes that were not committed.
    pub fn end(&mut self) -> Res<()> {
        if self.disk.is_none() { self.reading = false; return Ok(()) }
        // writers in WAL mode do not always change the header, which is what `look` goes by
        if self.writing || self.head[19] == 2 { self.forget() }
        self.lock.down(self.disk.as_ref().expect("a file"), Level::None)?;
        Ok(())
    }
    /// The state now, to go back to within this transaction.
    pub fn snapshot(&self) -> Snapshot { Snapshot { nodes: self.nodes.clone(), touched: self.touched.clone(), plain: self.plain.clone(), freed: self.freed.clone(), head: self.head, count: self.count, writing: self.writing, size: (self.size, self.room) } }
    pub fn restore(&mut self, s: Snapshot) { (self.nodes, self.touched, self.plain, self.freed, self.head, self.count, self.writing, (self.size, self.room)) = (s.nodes, s.touched, s.plain, s.freed, s.head, s.count, s.writing, s.size); self.epoch += 1 }
    /// Takes the pages of another database in place of its own, as VACUUM does.
    pub fn adopt(&mut self, o: File) {
        let keep = self.head;
        (self.nodes, self.plain, self.head, self.size, self.room, self.count) = (o.nodes, o.plain, o.head, o.size, o.room, o.count);
        // versions, and what the user has set
        for at in [18, 19, 24, 25, 26, 27, 40, 41, 42, 43, 48, 49, 50, 51, 60, 61, 62, 63, 68, 69, 70, 71] { self.head[at] = keep[at] }
        self.freed.clear();
        self.touched = self.nodes.keys().copied().collect();
        self.epoch += 1;
    }
    /// Gives up the changes since `begin_write`. A database in memory has nothing to go back to: take a `Snapshot` before changing it.
    pub fn rollback(&mut self) -> Res<()> {
        if self.disk.is_none() { self.writing = false; return Ok(()) }
        self.forget();
        self.ease()?;
        self.look()
    }
    /// Back to reading after a write. In WAL mode others would write while this one reads, so
    /// there the file stays closed to them.
    fn ease(&mut self) -> Res<()> { if self.head[19] != 2 { self.lock.down(self.disk.as_ref().expect("a file"), Level::Shared)? } Ok(()) }
    fn forget(&mut self) {
        self.nodes.clear();
        self.touched.clear();
        self.plain.clear();
        self.freed.clear();
        self.seen = None;
        self.writing = false;
        self.epoch += 1;
    }

    /// Reads the header, and drops cached pages if another connection has written since.
    fn look(&mut self) -> Res<()> {
        let len = self.disk().metadata()?.len();
        if len == 0 { if self.seen.is_some() || self.count > 0 { self.forget() } self.count = 0; self.head = [0; 100]; return Ok(()) }
        if len < 512 { return corrupt("the file is shorter than a page") }
        let mut h = [0; 100];
        read_at(self.disk(), &mut h, 0)?;
        if self.seen == Some(h) { return Ok(()) }
        self.forget();
        if h[..16] != *MAGIC { return corrupt("the file is not a database") }
        let size = match u16::from_be_bytes([h[16], h[17]]) as usize { 1 => 65536, n => n };
        if !size.is_power_of_two() || size < 512 || size - (h[20] as usize) < 480 || h[21..24] != [64, 32, 32] { return corrupt("the header has impossible sizes") }
        if h[19] > 2 { return Err(Error::Unsupported("a file made by a newer SQLite")) }
        if !(0..=4).contains(&be(&h, 44)) || be(&h, 56) > 3 { return corrupt("the header has an unknown format") }
        let real = len / size as u64;
        // the count in the header is good only if the last writer knew about it
        let said = if h[24..28] == h[92..96] { be(&h, 28) as u64 } else { 0 };
        let count = if said > 0 { said } else { real };
        if count > real || count > 0xffff_fffe { return corrupt("the file is shorter than its header says") }
        (self.head, self.size, self.room, self.count, self.seen) = (h, size, size - h[20] as usize, count as u32, Some(h));
        Ok(())
    }

    // ---- recovery ----

    fn recover(&mut self) -> Res<()> {
        let journal = self.beside("-journal");
        if fs::metadata(&journal).is_ok_and(|m| m.len() > 0) && !self.lock.reserved_elsewhere(self.disk())? {
            self.wait_alone()?;
            // it may be gone by now
            match fs::read(&journal) { Ok(j) => { self.roll_back(&j)?; fs::remove_file(&journal)?; self.sync_dir()? } Err(e) if e.kind() == ErrorKind::NotFound => {} Err(e) => return Err(e.into()) }
            self.seen = None;
            self.lock.down(self.disk.as_ref().expect("a file"), Level::Shared)?;
        }
        // a WAL may also be there for a file whose header is only in the WAL
        let wal = self.beside("-wal");
        let mut v = [0; 2];
        let marked = read_at(self.disk(), &mut v, 18).is_ok() && v[1] == 2;
        if marked || fs::metadata(&wal).is_ok_and(|m| m.len() > 0) {
            // Connections in WAL mode hold SHARED for as long as they are open. Alone, this one
            // needs no part in their shared memory, and can move the WAL into the file.
            self.wait_alone()?;
            match fs::read(&wal) { Ok(w) => { self.check_point(&w)?; fs::remove_file(&wal)?; let _ = fs::remove_file(self.beside("-shm")); self.sync_dir()?; self.seen = None } Err(e) if e.kind() == ErrorKind::NotFound => {} Err(e) => return Err(e.into()) }
        }
        Ok(())
    }
    fn wait_alone(&mut self) -> Res<()> {
        let r = self.wait(Level::Exclusive);
        if r.is_err() { self.lock.down(self.disk.as_ref().expect("a file"), Level::None)? }
        r
    }
    /// Puts the pages in a journal back.
    fn roll_back(&mut self, j: &[u8]) -> Res<()> {
        // a journal that is one of several names the file that ties them together; once that is
        // gone, all of them have been committed
        if j.len() > 16 && j[j.len() - 8..] == JOURNAL {
            let n = be(j, j.len() - 16) as usize;
            if n > 0 && n < j.len() - 16 {
                let name = &j[j.len() - 16 - n..j.len() - 16];
                let sum = name.iter().fold(0u32, |a, b| a.wrapping_add(*b as i8 as u32));
                if sum == be(j, j.len() - 12) && std::str::from_utf8(name).is_ok_and(|n| !Path::new(n).exists()) { return Ok(()) }
            }
        }
        let (mut at, mut first) = (0usize, None);
        let mut done: BTreeSet<u32> = BTreeSet::new();
        while at + 28 <= j.len() && j[at..at + 8] == JOURNAL {
            let (n, nonce, pages, sector, size) = (be(j, at + 8), be(j, at + 12), be(j, at + 16), be(j, at + 20) as usize, be(j, at + 24) as usize);
            if first.is_none() {
                if !size.is_power_of_two() || !(512..=65536).contains(&size) || !sector.is_power_of_two() || !(32..=65536).contains(&sector) { return Ok(()) }
                first = Some((pages, sector, size));
            }
            let (_, sector, size) = first.expect("just set");
            at += sector;
            let n = if n == u32::MAX { j.len().saturating_sub(at) / (size + 8) } else { n as usize };
            for _ in 0..n {
                let Some(r) = j.get(at..at + size + 8) else { break };
                let (p, data, sum) = (be(r, 0), &r[4..4 + size], be(r, 4 + size));
                if p == 0 || checksum(nonce, data) != sum { break }
                // only the first copy of a page is from before the transaction
                if p <= first.expect("set").0 && done.insert(p) { write_at(self.disk(), data, (p as u64 - 1) * size as u64)? }
                at += size + 8;
            }
            at = at.next_multiple_of(sector);
        }
        if let Some((pages, _, size)) = first { self.disk().set_len(pages as u64 * size as u64)?; self.disk().sync_all()? }
        Ok(())
    }
    /// Copies the last committed version of each page in a WAL to the file.
    fn check_point(&mut self, w: &[u8]) -> Res<()> {
        if w.len() < 32 || !matches!(be(w, 0), 0x377f_0682 | 0x377f_0683) { return Ok(()) }
        let big = be(w, 0) & 1 == 1;
        let sum = |mut s: (u32, u32), b: &[u8]| {
            for c in b.chunks_exact(8) {
                let n = |i: usize| { let x: [u8; 4] = c[i..i + 4].try_into().expect("4 bytes"); if big { u32::from_be_bytes(x) } else { u32::from_le_bytes(x) } };
                s.0 = s.0.wrapping_add(n(0)).wrapping_add(s.1);
                s.1 = s.1.wrapping_add(n(4)).wrapping_add(s.0);
            }
            s
        };
        let size = be(w, 8) as usize;
        if !size.is_power_of_two() || !(512..=65536).contains(&size) { return Ok(()) }
        let mut s = sum((0, 0), &w[..24]);
        if s != (be(w, 24), be(w, 28)) { return Ok(()) }
        if be(w, 4) != 3007000 { return Err(Error::Unsupported("a WAL made by a newer SQLite")) }
        let (mut pages, mut open, mut count) = (BTreeMap::new(), vec![], None);
        let mut at = 32;
        while let Some(f) = w.get(at..at + 24 + size) {
            let p = be(f, 0);
            if p == 0 || f[8..16] != w[16..24] { break }
            s = sum(sum(s, &f[..8]), &f[24..]);
            if s != (be(f, 16), be(f, 20)) { break }
            open.push((p, at + 24));
            if be(f, 4) > 0 { pages.extend(open.drain(..)); count = Some(be(f, 4)) }
            at += 24 + size;
        }
        let Some(count) = count else { return Ok(()) };
        for (p, at) in pages { if p <= count { write_at(self.disk(), &w[at..at + size], (p as u64 - 1) * size as u64)? } }
        self.disk().set_len(count as u64 * size as u64)?;
        self.disk().sync_all()?;
        Ok(())
    }
    fn sync_dir(&self) -> Res<()> {
        #[cfg(unix)]
        { let d = self.path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new(".")); fs::File::open(d)?.sync_all()? }
        Ok(())
    }

    // ---- commit ----

    /// Makes the changes permanent. If this fails, nothing was changed, or the journal is still
    /// there for the next connection to put things back.
    pub fn commit(&mut self) -> Res<()> {
        if !self.writing { return Ok(()) }
        if self.disk.is_none() { self.writing = false; self.touched.clear(); self.freed.clear(); return Ok(()) }
        if self.touched.is_empty() && self.plain.is_empty() { self.writing = false; return self.ease() }
        let n = be(&self.head, 24).wrapping_add(1);
        for (at, v) in [(24, n), (28, self.count), (92, n), (96, 3045000)] { put(&mut self.head, at, v) }
        self.touched.insert(1);
        self.node(1)?;
        if be(&self.head, 52) > 0 { self.map_pointers()? }
        let mut out: BTreeMap<u32, Vec<u8>> = std::mem::take(&mut self.plain);
        for p in &self.touched { let b = self.nodes[p].write(self.size, self.room, (*p == 1).then_some(&self.head))?; out.insert(*p, b); }
        // free pages in the middle keep what they had; one at the end must exist all the same
        if self.count > self.was && !out.contains_key(&self.count) { out.insert(self.count, vec![0; self.size]); }

        let path = self.beside("-journal");
        let r = self.write_all(&path, &out);
        if r.is_err() {
            // the file may be half written; the journal stays and is rolled back on the next read
            self.forget();
            self.lock.down(self.disk.as_ref().expect("a file"), Level::None)?;
            return r;
        }
        self.seen = Some(self.head);
        self.touched.clear();
        self.freed.clear();
        self.writing = false;
        self.ease()
    }
    fn write_all(&mut self, path: &Path, out: &BTreeMap<u32, Vec<u8>>) -> Res<()> {
        let old: Vec<u32> = out.keys().copied().filter(|p| *p <= self.was).collect();
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.subsec_nanos() ^ d.as_secs() as u32);
        let mut j = vec![0u8; 512];
        j[..8].copy_from_slice(&JOURNAL);
        for (at, v) in [(12, nonce), (16, self.was), (20, 512), (24, self.size as u32)] { put(&mut j, at, v) }
        let n = old.len() as u32;
        let mut b = vec![0; self.size];
        for p in old {
            read_at(self.disk(), &mut b, (p as u64 - 1) * self.size as u64)?;
            j.extend(p.to_be_bytes());
            j.extend(&b);
            j.extend(checksum(nonce, &b).to_be_bytes());
        }
        let mut f = fs::File::create(path)?;
        // nothing in the file has changed yet, so a journal that cannot be written is just removed
        // the count goes in once the pages are safe, so that a torn journal is an empty one
        if let Err(e) = f.write_all(&j).and_then(|_| f.sync_all()).and_then(|_| write_at(&f, &n.to_be_bytes(), 8)).and_then(|_| f.sync_all()) { let _ = fs::remove_file(path); return Err(e.into()) }
        if let Err(e) = self.sync_dir().and_then(|_| self.wait(Level::Exclusive)) { let _ = fs::remove_file(path); return Err(e) }
        for (p, b) in out { write_at(self.disk(), b, (*p as u64 - 1) * self.size as u64)? }
        if self.count < self.was { self.disk().set_len(self.count as u64 * self.size as u64)? }
        self.disk().sync_all()?;
        // this is the moment of the commit
        fs::remove_file(path)?;
        self.sync_dir()
    }

    // ---- pages ----

    pub(super) fn raw(&self, p: u32) -> Res<Vec<u8>> {
        if p == 0 || p > self.count { return corrupt(format!("page {p} is outside the file")) }
        if let Some(b) = self.plain.get(&p) { return Ok(b.clone()) }
        if self.disk.is_none() || (p > self.was && self.writing) { return corrupt(format!("page {p} was never written")) }
        let mut b = vec![0; self.size];
        read_at(self.disk(), &mut b, (p as u64 - 1) * self.size as u64)?;
        Ok(b)
    }
    /// A page for the locks or the pointer map, which trees must not use?
    fn special(&self, p: u32) -> bool { p as u64 == LOCK_BYTE / self.size as u64 + 1 || self.map_page(p) == Some(p) }
    /// The pointer map page that covers `p`, in an auto-vacuum database.
    fn map_page(&self, p: u32) -> Option<u32> {
        if be(&self.head, 52) == 0 || p < 2 { return None }
        let per = (self.room / 5) as u32 + 1;
        let m = (p - 2) / per * per + 2;
        Some(if m as u64 == LOCK_BYTE / self.size as u64 + 1 { m + 1 } else { m })
    }
    /// A page to use, from the free list or the end of the file.
    pub(super) fn take_page(&mut self) -> Res<u32> {
        let trunk = be(&self.head, 32);
        let free = be(&self.head, 36);
        let p = if trunk > 0 {
            let mut t = self.raw(trunk)?;
            let n = be(&t, 4) as usize;
            if n > self.room / 4 - 2 || free == 0 { return corrupt("the free list is damaged") }
            put(&mut self.head, 36, free - 1);
            if n == 0 { put(&mut self.head, 32, be(&t, 0)); trunk } else { put(&mut t, 4, n as u32 - 1); let p = be(&t, 4 + 4 * n); self.plain.insert(trunk, t); p }
        } else {
            loop { if self.count >= 0xffff_fffe { return Err(Error::Unsupported("a file with that many pages")) } self.count += 1; if !self.special(self.count) { break self.count } }
        };
        if p < 2 || p > self.count || self.special(p) || self.touched.contains(&p) { return corrupt("the free list has a page in use") }
        self.touched.insert(1);
        self.freed.remove(&p);
        self.plain.remove(&p);
        self.nodes.remove(&p);
        Ok(p)
    }
    pub(super) fn free_page(&mut self, p: u32) -> Res<()> {
        if p < 2 || p > self.count || self.special(p) || !self.freed.insert(p) { return corrupt(format!("page {p} is used twice")) }
        self.nodes.remove(&p);
        self.touched.remove(&p);
        self.plain.remove(&p);
        let trunk = be(&self.head, 32);
        let free = be(&self.head, 36);
        put(&mut self.head, 36, free + 1);
        self.touched.insert(1);
        if trunk > 0 {
            let mut t = self.raw(trunk)?;
            let n = be(&t, 4) as usize;
            // old versions of SQLite misread trunks that are quite full
            if n < self.room / 4 - 8 { put(&mut t, 4, n as u32 + 1); put(&mut t, 8 + 4 * n, p); self.plain.insert(trunk, t); return Ok(()) }
        }
        let mut t = vec![0; self.size];
        put(&mut t, 0, trunk);
        put(&mut self.head, 32, p);
        self.plain.insert(p, t);
        Ok(())
    }
    /// Notes the parents of pages that changed hands, for auto-vacuum databases.
    fn map_pointers(&mut self) -> Res<()> {
        let mut set: Vec<(u32, u8, u32)> = self.freed.iter().map(|p| (*p, 2, 0)).collect();
        for p in self.touched.clone() {
            let (kids, chains) = { let n = &self.nodes[&p]; (n.children(), n.chains()) };
            set.extend(kids.into_iter().map(|k| (k, 5, p)));
            for first in chains {
                let (mut q, mut kind, mut from, mut left) = (first, 3, p, self.count);
                while q > 0 && left > 0 { set.push((q, kind, from)); (kind, from, left) = (4, q, left - 1); q = be(&self.raw(q)?, 0) }
            }
        }
        let mut top = 1;
        for e in self.schema()? { if e.root > 1 { if self.touched.contains(&e.root) || e.root > self.was { set.push((e.root, 1, 0)) } top = top.max(e.root) } }
        // SQLite keeps this at the largest root, to know where to put the next one
        put(&mut self.head, 52, top);
        for (p, kind, from) in set {
            let Some(m) = self.map_page(p).filter(|m| *m < p) else { return corrupt("a page has no place in the pointer map") };
            let mut b = if m > self.was && !self.plain.contains_key(&m) { vec![0; self.size] } else { self.raw(m)? };
            let at = (p - m - 1) as usize * 5;
            if at + 5 > self.room { return corrupt("a page has no place in the pointer map") }
            b[at] = kind;
            put(&mut b, at + 1, from);
            self.plain.insert(m, b);
        }
        Ok(())
    }
    /// The header fields that PRAGMAs show: 40 schema_version, 60 user_version, 68 application_id.
    pub fn field(&self, at: usize) -> u32 { be(&self.head, at) }
    pub fn set_field(&mut self, at: usize, v: u32) { put(&mut self.head, at, v); self.touched.insert(1); }
    pub fn page_size(&self) -> usize { self.size }
    /// For a new, empty database.
    pub fn set_page_size(&mut self, n: usize) { if self.count == 0 && n.is_power_of_two() && (512..=65536).contains(&n) { self.fresh = n } }
    pub fn page_count(&self) -> u32 { self.count }
    pub fn is_wal(&self) -> bool { self.head[19] == 2 }
    /// SQLite's schema cookie: other connections read the schema again when it changes.
    pub fn cookie(&self) -> u32 { be(&self.head, 40) }
    pub fn schema_changed(&mut self) -> Res<()> { let c = self.cookie().wrapping_add(1); put(&mut self.head, 40, c); self.touched.insert(1); Ok(()) }
    pub fn old_records(&self) -> bool { (1..4).contains(&be(&self.head, 44)) }
}

trait Exact { fn read_exact_into(self, b: &mut [u8]) -> bool; }
impl<R: std::io::Read> Exact for R { fn read_exact_into(mut self, b: &mut [u8]) -> bool { self.read_exact(b).is_ok() } }

/// SQLite's journal checksum: every 200th byte, from the end.
fn checksum(nonce: u32, b: &[u8]) -> u32 {
    let (mut s, mut i) = (nonce, b.len() as i64 - 200);
    while i > 0 { s = s.wrapping_add(b[i as usize] as u32); i -= 200 }
    s
}
