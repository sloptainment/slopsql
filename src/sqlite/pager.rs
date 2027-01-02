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
    /// what `PRAGMA synchronous` says: 0 waits for no disk, 1 once for the journal and once for the file, 2 also makes
    /// sure of the pages in the journal before it counts them, and 3 that the journal is gone
    pub sync: u8,
    /// did this connection leave an empty journal?
    emptied: bool,
    /// The journal of the last commit, and which file that is.
    kept: Option<(fs::File, u64)>,
    /// the first 100 bytes of the file, as this transaction sees them
    pub(super) head: [u8; 100],
    pub(super) size: usize,
    /// bytes of each page that are used
    pub(super) room: usize,
    pub(super) count: u32,
    /// pages when the transaction began
    was: u32,
    /// b-tree pages read or changed
    pages: Pages,
    /// pages that changed, some of them perhaps twice or no longer
    dirty: Vec<u32>,
    /// states to go back to, the newest last
    marks: Vec<Mark>,
    serial: u64,
    /// the table that got a new last row last, and its last leaf
    pub(super) tail: Option<(u32, u32)>,
    pub(super) scratch: Vec<u8>,
    /// counts the times that rows or keys moved between pages
    pub shape: u64,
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

#[derive(Clone, Default)]
enum Page { #[default] None, Tree(Rc<Node>), /** overflow, free list, pointer map */ Plain(Rc<Vec<u8>>) }
#[derive(Clone, Default)]
struct Slot { page: Page, dirty: bool, /** used since the last sweep */ used: bool, /** the mark that has this page as it was */ saved: u64 }
/// The pages in memory, by number.
#[derive(Default)]
struct Pages { v: Vec<Option<Box<[Slot]>>>, /** how many were read */ loaded: usize }
impl Pages {
    #[inline]
    fn get(&self, p: u32) -> Option<&Slot> { self.v.get(p as usize >> 8)?.as_ref().map(|c| &c[p as usize & 255]) }
    #[inline]
    fn at(&mut self, p: u32) -> &mut Slot {
        let c = p as usize >> 8;
        if c >= self.v.len() { self.v.resize_with(c + 1, || None) }
        &mut self.v[c].get_or_insert_with(|| vec![Slot::default(); 256].into())[p as usize & 255]
    }
    /// Drops pages that were not used lately and are as they are in the file.
    fn sweep(&mut self) {
        self.loaded = 0;
        for s in self.v.iter_mut().flatten().flat_map(|c| c.iter_mut()) { if !s.dirty && !s.used { s.page = Page::None } else { self.loaded += !matches!(s.page, Page::None) as usize; s.used = false } }
    }
}
/// A state to go back to: pages as they were before they first changed since.
struct Mark { serial: u64, old: HashMap<u32, Slot, std::hash::BuildHasherDefault<crate::earley::Fx>>, head: [u8; 100], count: u32, size: (usize, usize), freed: BTreeSet<u32> }
/// Does a journal say something? One that starts with a zero was done with. Not being able to tell
/// is an error: to go on without a journal that is needed would ruin the file.
fn says(f: &fs::File) -> std::io::Result<bool> { let mut b = [0]; match read_at(f, &mut b, 0) { Ok(()) => Ok(b[0] != 0), Err(e) if e.kind() == ErrorKind::UnexpectedEof => Ok(false), Err(e) => Err(e) } }
fn live(p: &Path) -> std::io::Result<bool> { match fs::File::open(p) { Ok(f) => says(&f), Err(e) if e.kind() == ErrorKind::NotFound => Ok(false), Err(e) => Err(e) } }
/// Which file it is, where that can be told.
fn inode(m: &fs::Metadata) -> Option<u64> { #[cfg(unix)] { Some(std::os::unix::fs::MetadataExt::ino(m)) } #[cfg(not(unix))] { let _ = m; None } }
/// How much to keep of what was read, in bytes.
const KEEP: usize = 256 << 20;

impl Drop for File {
    fn drop(&mut self) {
        // takes the journal that is done with away, if nobody else is writing
        if !self.emptied || self.writing { return }
        let path = self.beside("-journal");
        let Some(f) = &self.disk else { return };
        if self.lock.up(f, Level::Shared).unwrap_or(false) && self.lock.up(f, Level::Reserved).unwrap_or(false) && matches!(live(&path), Ok(false)) { let _ = fs::remove_file(path); }
        let _ = self.lock.down(f, Level::None);
    }
}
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
        File { disk, path, lock: Lock::new(), patience: Duration::from_secs(5), sync: 2, emptied: false, kept: None, head: [0; 100], size: 4096, room: 4096, count: 0, was: 0, pages: Pages::default(), dirty: vec![], marks: vec![], serial: 0, tail: None, scratch: vec![], shape: 0, freed: BTreeSet::new(), writing: false, reading: false, epoch: 0, seen: None, fresh: 4096 }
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
            self.set_node(1, Node::empty(true, true, self.room));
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
    /// Notes the state now, to go back to within this transaction.
    pub fn mark(&mut self) {
        self.serial += 1;
        self.marks.push(Mark { serial: self.serial, old: HashMap::default(), head: self.head, count: self.count, size: (self.size, self.room), freed: self.freed.clone() });
    }
    pub fn marks(&self) -> usize { self.marks.len() }
    /// Forgets the newest mark, but not the changes since.
    pub fn unmark(&mut self) {
        let Some(m) = self.marks.pop() else { return };
        let Some(up) = self.marks.last_mut() else { return };
        for (p, s) in m.old { self.pages.at(p).saved = up.serial; up.old.entry(p).or_insert(s); }
    }
    /// Goes back to the newest mark, which goes too.
    pub fn back(&mut self) {
        let Some(m) = self.marks.pop() else { return };
        for (p, s) in m.old { if s.dirty { self.dirty.push(p) } *self.pages.at(p) = Slot { saved: 0, ..s } }
        if self.cookie() != be(&m.head, 40) { self.epoch += 1 }
        (self.head, self.count, self.freed, (self.size, self.room)) = (m.head, m.count, m.freed, m.size);
        self.tail = None;
    }
    /// A page is about to change.
    #[inline]
    fn changing(&mut self, p: u32) -> &mut Slot {
        let s = self.pages.at(p);
        if let Some(m) = self.marks.last_mut() { if s.saved != m.serial { m.old.entry(p).or_insert_with(|| s.clone()); s.saved = m.serial } }
        if !s.dirty { s.dirty = true; self.dirty.push(p) }
        s
    }
    /// Brings a b-tree page in.
    #[inline]
    pub(super) fn node(&mut self, p: u32) -> Res<&Rc<Node>> {
        if !matches!(self.pages.get(p), Some(Slot { page: Page::Tree(_), .. })) { self.bring(p)? }
        let s = self.pages.at(p);
        s.used = true;
        match &s.page { Page::Tree(n) => Ok(n), _ => unreachable!() }
    }
    /// A b-tree page that is in memory.
    #[inline]
    pub(super) fn peek(&self, p: u32) -> Option<&Rc<Node>> { match self.pages.get(p) { Some(Slot { page: Page::Tree(n), .. }) => Some(n), _ => None } }
    #[cold]
    fn bring(&mut self, p: u32) -> Res<()> {
        let n = Node::read(Rc::unwrap_or_clone(self.raw(p)?), p, self.room)?;
        if self.pages.loaded * self.size > KEEP && self.disk.is_some() { self.pages.sweep() }
        self.pages.loaded += 1;
        self.pages.at(p).page = Page::Tree(Rc::new(n));
        Ok(())
    }
    /// The same, to change it.
    #[inline]
    pub(super) fn edit(&mut self, p: u32) -> Res<&mut Node> {
        if !self.writing { return Err(Error::Unsupported("writing outside a write transaction")) }
        self.node(p)?;
        match &mut self.changing(p).page { Page::Tree(n) => Ok(Rc::make_mut(n)), _ => unreachable!() }
    }
    pub(super) fn set_node(&mut self, p: u32, n: Node) { self.changing(p).page = Page::Tree(Rc::new(n)) }
    pub(super) fn set_plain(&mut self, p: u32, b: Vec<u8>) { self.changing(p).page = Page::Plain(Rc::new(b)) }
    fn drop_page(&mut self, p: u32) { let s = self.changing(p); s.page = Page::None; s.dirty = false }
    fn is_dirty(&self, p: u32) -> bool { self.pages.get(p).is_some_and(|s| s.dirty) }
    /// The numbers of the changed pages, in order.
    fn changed(&mut self) -> Vec<u32> { let mut d = std::mem::take(&mut self.dirty); d.sort_unstable(); d.dedup(); d.retain(|p| self.is_dirty(*p)); self.dirty = d.clone(); d }
    /// Takes the pages of another database in place of its own, as VACUUM does.
    pub fn adopt(&mut self, o: File) {
        let keep = self.head;
        for p in 1..=self.count { if self.pages.get(p).is_some_and(|s| !matches!(s.page, Page::None)) || p <= o.count { self.drop_page(p) } }
        (self.head, self.size, self.room, self.count, self.tail) = (o.head, o.size, o.room, o.count, None);
        for p in 1..=o.count { if let Some(s) = o.pages.get(p) { if !matches!(s.page, Page::None) { self.changing(p).page = s.page.clone() } } }
        // versions, and what the user has set
        for at in [18, 19, 24, 25, 26, 27, 40, 41, 42, 43, 48, 49, 50, 51, 60, 61, 62, 63, 68, 69, 70, 71] { self.head[at] = keep[at] }
        self.freed.clear();
        self.epoch += 1;
    }
    /// Gives up the changes since `begin_write`. A database in memory goes back to its first mark.
    pub fn rollback(&mut self) -> Res<()> {
        if !self.writing { return Ok(()) }
        if self.disk.is_none() { while !self.marks.is_empty() { self.back() } self.writing = false; self.dirty.clear(); return Ok(()) }
        self.marks.clear();
        for p in self.changed() { *self.pages.at(p) = Slot::default() }
        self.dirty.clear();
        self.freed.clear();
        self.tail = None;
        self.writing = false;
        let head = self.seen.take().unwrap_or([0; 100]);
        if self.cookie() != be(&head, 40) || self.was == 0 { self.forget() } else { (self.head, self.count, self.seen) = (head, self.was, Some(head)) }
        self.ease()?;
        self.look()
    }
    /// Back to reading after a write. In WAL mode others would write while this one reads, so
    /// there the file stays closed to them.
    fn ease(&mut self) -> Res<()> { if self.head[19] != 2 { self.lock.down(self.disk.as_ref().expect("a file"), Level::Shared)? } Ok(()) }
    fn forget(&mut self) {
        self.pages = Pages::default();
        self.dirty.clear();
        self.marks.clear();
        self.tail = None;
        self.freed.clear();
        self.seen = None;
        self.writing = false;
        self.epoch += 1;
    }

    /// Reads the header, and drops cached pages if another connection has written since.
    fn look(&mut self) -> Res<()> {
        let len = self.disk().metadata()?.len();
        if len == 0 { if self.seen.is_some() || self.count > 0 { self.forget() } self.count = 0; self.head = [0; 100]; return Ok(()) }
        if len < 512 { return Err(Error::Stranger) }
        let mut h = [0; 100];
        read_at(self.disk(), &mut h, 0)?;
        if self.seen == Some(h) { return Ok(()) }
        self.forget();
        if h[..16] != *MAGIC { return Err(Error::Stranger) }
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

    /// Is there a journal that says something, perhaps of a process that did not get to the end?
    fn hot(&self, p: &Path) -> Res<bool> {
        let m = match fs::metadata(p) { Ok(m) => m, Err(e) if e.kind() == ErrorKind::NotFound => return Ok(false), Err(e) => return Err(e.into()) };
        Ok(match &self.kept { Some((f, n)) if inode(&m) == Some(*n) => says(f)?, _ => m.len() > 0 && live(p)? })
    }
    fn recover(&mut self) -> Res<()> {
        let journal = self.beside("-journal");
        if self.hot(&journal)? && !self.lock.reserved_elsewhere(self.disk())? {
            self.wait_alone()?;
            // it may be gone by now
            match fs::read(&journal) { Ok(j) if j.first().is_none_or(|c| *c == 0) => {} Ok(j) => { self.roll_back(&j)?; fs::remove_file(&journal)?; self.sync_dir()? } Err(e) if e.kind() == ErrorKind::NotFound => {} Err(e) => return Err(e.into()) }
            self.seen = None;
            self.lock.down(self.disk.as_ref().expect("a file"), Level::Shared)?;
        }
        // a WAL may also be there for a file whose header is only in the WAL
        let wal = self.beside("-wal");
        let mut v = [0; 2];
        let marked = match read_at(self.disk(), &mut v, 18) { Ok(()) => v[1] == 2, Err(e) if e.kind() == ErrorKind::UnexpectedEof => false, Err(e) => return Err(e.into()) };
        let has = match fs::metadata(&wal) { Ok(m) => m.len() > 0, Err(e) if e.kind() == ErrorKind::NotFound => false, Err(e) => return Err(e.into()) };
        if marked || has {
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
        'all: while at + 28 <= j.len() && j[at..at + 8] == JOURNAL {
            let (n, nonce, pages, sector, size) = (be(j, at + 8), be(j, at + 12), be(j, at + 16), be(j, at + 20) as usize, be(j, at + 24) as usize);
            if first.is_none() {
                if !size.is_power_of_two() || !(512..=65536).contains(&size) || !sector.is_power_of_two() || !(32..=65536).contains(&sector) { return Ok(()) }
                first = Some((pages, sector, size));
            }
            let (_, sector, size) = first.expect("just set");
            at += sector;
            let n = if n == u32::MAX { j.len().saturating_sub(at) / (size + 8) } else { n as usize };
            for _ in 0..n {
                // what comes after a record that is not whole does not count
                let Some(r) = j.get(at..at + size + 8) else { break 'all };
                let (p, data, sum) = (be(r, 0), &r[4..4 + size], be(r, 4 + size));
                // no page is where the locks are
                if p == 0 || p as u64 == LOCK_BYTE / size as u64 + 1 { break 'all }
                // those past the end were added by the transaction
                if p <= first.expect("set").0 {
                    if checksum(nonce, data) != sum { break 'all }
                    write_at(self.disk(), data, (p as u64 - 1) * size as u64)?
                }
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
        if self.disk.is_none() { self.writing = false; self.dirty.clear(); self.freed.clear(); self.marks.clear(); return Ok(()) }
        self.marks.clear();
        if self.changed().is_empty() { self.writing = false; return self.ease() }
        let n = be(&self.head, 24).wrapping_add(1);
        for (at, v) in [(24, n), (28, self.count), (92, n), (96, 3045000)] { put(&mut self.head, at, v) }
        self.edit(1)?;
        if be(&self.head, 52) > 0 { self.map_pointers()? }
        let all = self.changed();
        let mut out: BTreeMap<u32, Rc<Vec<u8>>> = BTreeMap::new();
        for p in &all { match &self.pages.at(*p).page { Page::Tree(n) => { let b = n.write(self.size, (*p == 1).then_some(&self.head))?; out.insert(*p, Rc::new(b)); } Page::Plain(b) => { out.insert(*p, b.clone()); } Page::None => {} } }
        // free pages in the middle keep what they had; one at the end must exist all the same
        if self.count > self.was && !out.contains_key(&self.count) { out.insert(self.count, Rc::new(vec![0; self.size])); }

        let path = self.beside("-journal");
        let r = self.write_all(&path, &out);
        if r.is_err() {
            // the file may be half written; the journal stays and is rolled back on the next read
            self.forget();
            self.lock.down(self.disk.as_ref().expect("a file"), Level::None)?;
            return r;
        }
        self.seen = Some(self.head);
        for p in &all { self.pages.at(*p).dirty = false }
        self.dirty.clear();
        self.freed.clear();
        self.writing = false;
        self.ease()
    }
    fn write_all(&mut self, path: &Path, out: &BTreeMap<u32, Rc<Vec<u8>>>) -> Res<()> {
        let old: Vec<u32> = out.keys().copied().filter(|p| *p <= self.was).collect();
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.subsec_nanos() ^ d.as_secs() as u32);
        let n = old.len() as u32;
        let mut j = Vec::with_capacity(old.len() * (self.size + 8));
        let mut b = vec![0; self.size];
        for p in old {
            read_at(self.disk(), &mut b, (p as u64 - 1) * self.size as u64)?;
            j.extend(p.to_be_bytes());
            j.extend(&b);
            j.extend(checksum(nonce, &b).to_be_bytes());
        }
        // A journal without a header may be there from the last commit. Then the directory knows
        // about it, and there is no space to find for it
        let now = fs::metadata(path).ok();
        let known = now.is_some();
        let f = match self.kept.take() { Some((f, n)) if now.as_ref().and_then(inode) == Some(n) => f, _ => fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path)? };
        let sync = self.sync;
        let flush = |f: &fs::File| if sync > 0 { f.sync_data() } else { Ok(()) };
        // what an older one left after this one must not look like more of it
        let end = j.len().next_multiple_of(512);
        j.resize(end + 8, 0);
        let mut head = [0; 512];
        head[..8].copy_from_slice(&JOURNAL);
        for (at, v) in [(8, n), (12, nonce), (16, self.was), (20, 512), (24, self.size as u32)] { put(&mut head, at, v) }
        // Nothing in the file has changed yet, so a journal that cannot be written is just removed.
        // The header goes in once the pages are safe, so that a torn journal is none
        let write = || {
            write_at(&f, &j, 512)?;
            if sync > 1 { flush(&f)? }
            write_at(&f, &head, 0)?;
            flush(&f)
        };
        if let Err(e) = write() { let _ = fs::remove_file(path); return Err(e.into()) }
        if let Err(e) = (if sync > 0 && !known { self.sync_dir() } else { Ok(()) }).and_then(|_| self.wait(Level::Exclusive)) { let _ = fs::remove_file(path); return Err(e) }
        // pages beside each other go in one piece
        let (mut run, mut at): (Vec<u8>, u32) = (vec![], 0);
        for (p, b) in out {
            if !run.is_empty() && (*p != at + (run.len() / self.size) as u32 || run.len() >= 1 << 20) { write_at(self.disk(), &run, (at as u64 - 1) * self.size as u64)?; run.clear() }
            if run.is_empty() { at = *p }
            run.extend_from_slice(b);
        }
        if !run.is_empty() { write_at(self.disk(), &run, (at as u64 - 1) * self.size as u64)? }
        if self.count < self.was { self.disk().set_len(self.count as u64 * self.size as u64)? }
        flush(self.disk())?;
        // this is the moment of the commit
        if sync > 2 { fs::remove_file(path)?; return self.sync_dir() }
        // A journal without a header counts as none, and that has to be safe before the next one goes
        // over it. A file that stays as long as it is takes the disk less time than a new one
        write_at(&f, &[0; 28], 0)?;
        flush(&f)?;
        if j.len() > 1 << 20 { f.set_len(0)? }
        self.emptied = true;
        self.kept = f.metadata().ok().and_then(|m| inode(&m)).map(|n| (f, n));
        Ok(())
    }

    // ---- pages ----

    /// The bytes of a page that is not in a tree, or not in one yet.
    pub(super) fn raw(&self, p: u32) -> Res<Rc<Vec<u8>>> {
        if p == 0 || p > self.count { return corrupt(format!("page {p} is outside the file")) }
        match self.pages.get(p) { Some(Slot { page: Page::Plain(b), .. }) => return Ok(b.clone()), Some(Slot { page: Page::Tree(_), dirty: true, .. }) => return corrupt(format!("page {p} is used twice")), _ => {} }
        if self.disk.is_none() || (p > self.was && self.writing) { return corrupt(format!("page {p} was never written")) }
        let mut b = vec![0; self.size];
        read_at(self.disk(), &mut b, (p as u64 - 1) * self.size as u64)?;
        Ok(Rc::new(b))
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
            let mut t = Rc::unwrap_or_clone(self.raw(trunk)?);
            let n = be(&t, 4) as usize;
            if n > self.room / 4 - 2 || free == 0 { return corrupt("the free list is damaged") }
            put(&mut self.head, 36, free - 1);
            if n == 0 { put(&mut self.head, 32, be(&t, 0)); trunk } else { put(&mut t, 4, n as u32 - 1); let p = be(&t, 4 + 4 * n); self.set_plain(trunk, t); p }
        } else {
            if free > 0 { return corrupt("the free list is damaged") }
            loop { if self.count >= 0xffff_fffe { return Err(Error::Unsupported("a file with that many pages")) } self.count += 1; if !self.special(self.count) { break self.count } }
        };
        if p < 2 || p > self.count || self.special(p) || matches!(self.pages.get(p), Some(Slot { page: Page::Tree(_), dirty: true, .. })) { return corrupt("the free list has a page in use") }
        self.touch_head();
        self.freed.remove(&p);
        self.drop_page(p);
        Ok(p)
    }
    pub(super) fn free_page(&mut self, p: u32) -> Res<()> {
        if p < 2 || p > self.count || self.special(p) || !self.freed.insert(p) { return corrupt(format!("page {p} is used twice")) }
        self.drop_page(p);
        let trunk = be(&self.head, 32);
        let free = be(&self.head, 36);
        put(&mut self.head, 36, free + 1);
        self.touch_head();
        if trunk > 0 {
            let mut t = Rc::unwrap_or_clone(self.raw(trunk)?);
            let n = be(&t, 4) as usize;
            // old versions of SQLite misread trunks that are quite full
            if n < self.room / 4 - 8 { put(&mut t, 4, n as u32 + 1); put(&mut t, 8 + 4 * n, p); self.set_plain(trunk, t); return Ok(()) }
        }
        let mut t = vec![0; self.size];
        put(&mut t, 0, trunk);
        put(&mut self.head, 32, p);
        self.set_plain(p, t);
        Ok(())
    }
    /// The header changed, which is in page 1.
    fn touch_head(&mut self) { if !self.is_dirty(1) { let _ = self.edit(1); } }
    /// Notes the parents of pages that changed hands, for auto-vacuum databases.
    fn map_pointers(&mut self) -> Res<()> {
        let mut set: Vec<(u32, u8, u32)> = self.freed.iter().map(|p| (*p, 2, 0)).collect();
        let all = self.changed();
        for p in &all {
            let p = *p;
            let Page::Tree(n) = &self.pages.at(p).page else { continue };
            let (kids, chains) = (n.children(), n.chains());
            set.extend(kids.into_iter().map(|k| (k, 5, p)));
            for first in chains {
                let (mut q, mut kind, mut from, mut left) = (first, 3, p, self.count);
                while q > 0 && left > 0 { set.push((q, kind, from)); (kind, from, left) = (4, q, left - 1); q = be(&self.raw(q)?, 0) }
            }
        }
        let mut top = 1;
        for e in self.schema()? { if e.root > 1 { if self.is_dirty(e.root) || e.root > self.was { set.push((e.root, 1, 0)) } top = top.max(e.root) } }
        // SQLite keeps this at the largest root, to know where to put the next one
        put(&mut self.head, 52, top);
        for (p, kind, from) in set {
            let Some(m) = self.map_page(p).filter(|m| *m < p) else { return corrupt("a page has no place in the pointer map") };
            let mut b = if m > self.was && !self.is_dirty(m) { vec![0; self.size] } else { Rc::unwrap_or_clone(self.raw(m)?) };
            let at = (p - m - 1) as usize * 5;
            if at + 5 > self.room { return corrupt("a page has no place in the pointer map") }
            b[at] = kind;
            put(&mut b, at + 1, from);
            self.set_plain(m, b);
        }
        Ok(())
    }
    /// The header fields that PRAGMAs show: 40 schema_version, 60 user_version, 68 application_id.
    pub fn field(&self, at: usize) -> u32 { be(&self.head, at) }
    pub fn set_field(&mut self, at: usize, v: u32) { put(&mut self.head, at, v); self.touch_head(); }
    pub fn page_size(&self) -> usize { self.size }
    /// For a new, empty database.
    pub fn set_page_size(&mut self, n: usize) { if self.count == 0 && n.is_power_of_two() && (512..=65536).contains(&n) { self.fresh = n } }
    pub fn page_count(&self) -> u32 { self.count }
    pub fn is_wal(&self) -> bool { self.head[19] == 2 }
    /// SQLite's schema cookie: other connections read the schema again when it changes.
    pub fn cookie(&self) -> u32 { be(&self.head, 40) }
    pub fn schema_changed(&mut self) -> Res<()> { let c = self.cookie().wrapping_add(1); put(&mut self.head, 40, c); self.touch_head(); Ok(()) }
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
