//! Saving a database to one file.
//!
//! The file is a 16-byte header, then one record per committed transaction, only ever appended:
//!
//! ```text
//! payload length (8, little endian) | CRC-32 of those 8 bytes (4) | CRC-32 of the payload (4) | payload
//! ```
//!
//! A payload is a list of operations. Changes to rows are stored as values. Changes to the schema
//! are stored as the SQL that made them and re-run on load, so files do not depend on how the
//! engine represents a bound expression. A crash can only leave an unfinished last record, which
//! the next open drops.
use super::exec::Row;
use super::tree::Tree;
use super::value::*;
use super::table::{by_id, Table};
use super::{Db, Engine};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs::{File, OpenOptions, TryLockError};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::rc::Rc;

const MAGIC: &[u8; 16] = b"slopsql db v2\n\0\0";
/// Version 1 located rows by position. It is still read, and becomes version 2 when opened.
const MAGIC1: &[u8; 16] = b"slopsql db v1\n\0\0";
const HEAD: usize = 16;

/// One step of a transaction.
pub(super) enum Op {
    Ddl(String),
    /// the whole content of a table
    Rows(String, Vec<i64>, Tree),
    /// ids go on from the last
    Push(String, Vec<Row>),
    /// by row id
    Edit(String, Vec<(u64, Option<Row>)>),
    /// version 1: by position
    EditAt(String, Vec<(u64, Option<Row>)>),
    Next(String, Vec<i64>),
}

pub(super) struct Store {
    file: File,
    len: u64,
    /// a write failed, so memory and file may differ
    pub broken: bool,
}

fn io<T>(p: &Path, r: std::io::Result<T>) -> Res<T> { r.or_else(|e| err("58030", format!("{}: {e}", p.display()))) }
fn corrupt<T>(why: impl std::fmt::Display) -> Res<T> { err("XX001", format!("the database file is damaged: {why}")) }

fn crc(b: &[u8]) -> u32 {
    const T: [u32; 256] = {
        let (mut t, mut i) = ([0; 256], 0);
        while i < 256 {
            let (mut c, mut k) = (i as u32, 0);
            while k < 8 { c = if c & 1 == 1 { c >> 1 ^ 0xEDB8_8320 } else { c >> 1 }; k += 1 }
            t[i] = c;
            i += 1;
        }
        t
    };
    !b.iter().fold(!0, |c, x| c >> 8 ^ T[(c as u8 ^ x) as usize])
}

// ---- encoding ----

#[derive(Default)]
struct Out(Vec<u8>);
impl Out {
    fn n(&mut self, mut n: u64) { while n > 127 { self.0.push(n as u8 | 128); n >>= 7 } self.0.push(n as u8) }
    fn i(&mut self, i: i64) { self.n((i << 1 ^ i >> 63) as u64) }
    fn s(&mut self, s: &str) { self.n(s.len() as u64); self.0.extend(s.as_bytes()) }
    fn nexts(&mut self, v: &[i64]) { self.n(v.len() as u64); for i in v { self.i(*i) } }
    fn row(&mut self, r: &[Value]) {
        self.n(r.len() as u64);
        for v in r {
            match v {
                Value::Null => self.0.push(0),
                Value::Bool(b) => self.0.push(1 + *b as u8),
                Value::Int(i) => { self.0.push(3); self.i(*i) }
                Value::Num(..) | Value::Big(_) => { let d = v.dec(); self.0.push(4); self.n(d.s as u64); self.0.extend(d.m.to_le_bytes()) }
                Value::Dbl(f) => { self.0.push(5); self.0.extend(f.to_bits().to_le_bytes()) }
                Value::Short(_) | Value::Long(_) => { self.0.push(6); self.s(v.text()) }
                Value::Date(d) => { self.0.push(7); self.i(*d as i64) }
                Value::Time(t) => { self.0.push(8); self.i(*t) }
                Value::Ts(t) => { self.0.push(9); self.i(*t) }
                Value::Iv(v) => { self.0.push(10); self.i(v.months as i64); self.i(v.days as i64); self.i(v.us) }
            }
        }
    }
    /// Ids are written as the gap to the one before.
    fn rows(&mut self, t: &Tree) { self.n(t.len() as u64); let mut next = 0; for (r, id) in t.iter() { self.n(id - next); next = id + 1; self.row(r) } }
    fn ops(&mut self, ops: &[Op]) {
        let mut i = 0;
        while let Some(op) = ops.get(i) {
            i += 1;
            match op {
                Op::Ddl(s) => { self.0.push(1); self.s(s) }
                Op::Rows(t, next, rows) => { self.0.push(6); self.s(t); self.nexts(next); self.rows(rows) }
                Op::Push(t, _) => {
                    // a run of inserts names its table once
                    let run = ops[i - 1..].iter().take_while(|o| matches!(o, Op::Push(u, _) if u == t)).count();
                    self.0.push(3);
                    self.s(t);
                    let rows = || ops[i - 1..i - 1 + run].iter().flat_map(|o| if let Op::Push(_, r) = o { &r[..] } else { &[] });
                    self.n(rows().count() as u64);
                    for r in rows() { self.row(r) }
                    i += run - 1;
                }
                Op::Edit(t, e) | Op::EditAt(t, e) => {
                    self.0.push(if matches!(op, Op::Edit(..)) { 7 } else { 4 });
                    self.s(t);
                    self.n(e.len() as u64);
                    for (at, r) in e { self.n(*at); self.0.push(r.is_some() as u8); if let Some(r) = r { self.row(r) } }
                }
                Op::Next(t, next) => { self.0.push(5); self.s(t); self.nexts(next) }
            }
        }
    }
    fn record(ops: &[Op]) -> Vec<u8> {
        let mut o = Out(vec![0; HEAD]);
        o.ops(ops);
        let n = ((o.0.len() - HEAD) as u64).to_le_bytes();
        let sum = crc(&o.0[HEAD..]);
        o.0[..8].copy_from_slice(&n);
        o.0[8..12].copy_from_slice(&crc(&n).to_le_bytes());
        o.0[12..HEAD].copy_from_slice(&sum.to_le_bytes());
        o.0
    }
}

/// Reads what `Out` wrote; `None` means the bytes make no sense.
struct In<'a>(&'a [u8]);
impl In<'_> {
    fn take(&mut self, n: usize) -> Option<&[u8]> { let (a, b) = self.0.split_at_checked(n)?; self.0 = b; Some(a) }
    fn b(&mut self) -> Option<u8> { self.take(1).map(|b| b[0]) }
    fn n(&mut self) -> Option<u64> {
        let mut v = 0;
        for i in 0..10 { let b = self.b()?; v |= ((b & 127) as u64) << (7 * i); if b < 128 { return Some(v) } }
        None
    }
    fn i(&mut self) -> Option<i64> { let n = self.n()?; Some((n >> 1) as i64 ^ -((n & 1) as i64)) }
    fn i32(&mut self) -> Option<i32> { self.i()?.try_into().ok() }
    fn s(&mut self) -> Option<String> { let n = self.n()?; String::from_utf8(self.take(n.try_into().ok()?)?.to_vec()).ok() }
    /// Collects without trusting the count for an allocation.
    fn many<T>(&mut self, mut f: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> { let n = self.n()?; (0..n).map(|_| f(self)).collect() }
    fn row(&mut self) -> Option<Row> {
        self.many(|s| Some(match s.b()? {
            0 => Value::Null,
            b @ 1..=2 => Value::Bool(b == 2),
            3 => Value::Int(s.i()?),
            4 => { let scale = s.n()?.try_into().ok()?; Value::num(Dec { s: scale, m: i128::from_le_bytes(s.take(16)?.try_into().ok()?) }) }
            5 => Value::Dbl(f64::from_bits(u64::from_le_bytes(s.take(8)?.try_into().ok()?))),
            6 => Value::str(s.s()?),
            7 => Value::Date(s.i32()?),
            8 => Value::Time(s.i()?),
            9 => Value::Ts(s.i()?),
            10 => Value::iv(Interval { months: s.i32()?, days: s.i32()?, us: s.i()? }),
            _ => return None,
        })).map(Into::into)
    }
    fn op(&mut self, out: &mut Vec<Op>) -> Option<()> {
        out.push(match self.b()? {
            1 => Op::Ddl(self.s()?),
            2 => Op::Rows(self.s()?, self.many(Self::i)?, Tree::from_sorted(self.many(Self::row)?.into_iter().zip(0..).collect())),
            3 => Op::Push(self.s()?, self.many(Self::row)?),
            k @ (4 | 7) => (if k == 7 { Op::Edit } else { Op::EditAt })(self.s()?, self.many(|s| { let at = s.n()?; Some((at, match s.b()? { 0 => None, 1 => Some(s.row()?), _ => return None })) })?),
            5 => Op::Next(self.s()?, self.many(Self::i)?),
            6 => {
                let (t, next) = (self.s()?, self.many(Self::i)?);
                let mut id = 0u64;
                Op::Rows(t, next, Tree::from_sorted(self.many(|s| { let at = id.checked_add(s.n()?)?; id = at.checked_add(1)?; Some((s.row()?, at)) })?))
            }
            _ => return None,
        });
        Some(())
    }
}

// ---- loading ----

/// Rebuilds a database. The schema is replayed on empty tables, with the rows kept beside it, so
/// no statement is evaluated twice and nothing depends on the clock.
#[derive(Default)]
struct Loader {
    schema: Engine,
    rows: BTreeMap<String, Tree>,
    ddl: Vec<String>,
    /// every table, view and index name there has ever been
    names: BTreeSet<String>,
    written: usize,
}
impl Loader {
    fn new() -> Self { Loader { schema: Engine { check_only: true, ..Engine::default() }, ..Self::default() } }
    fn apply(&mut self, op: Op) -> Res<()> {
        match op {
            Op::Ddl(sql) => {
                if let Err(e) = self.schema.step(&sql, 0).1 { return corrupt(format!("cannot repeat {sql:?}: {}", e.message)) }
                let db = &self.schema.db;
                self.rows.retain(|t, _| db.tables.contains_key(t));
                self.names.extend(db.tables.keys().chain(db.views.keys()).chain(db.tables.values().flat_map(|t| t.indexes.iter().chain(&t.uniques).map(|u| &u.name))).cloned());
                self.ddl.push(sql);
            }
            Op::Rows(t, next, rows) => { self.next(&t, next)?; self.written += rows.len(); self.rows.insert(t, rows); }
            Op::Push(t, new) => {
                self.written += new.len();
                let rows = self.rows.entry(t).or_default();
                let id = rows.last().map_or(0, |x| x.1 + 1);
                if rows.is_empty() { *rows = Tree::from_sorted(new.into_iter().zip(0..).collect()) } else { for x in new.into_iter().zip(id..) { rows.insert(x, by_id) } }
            }
            Op::EditAt(t, edits) => {
                let ids: Vec<u64> = self.rows.get(&t).map_or(vec![], |r| r.iter().map(|x| x.1).collect());
                let edits = edits.into_iter().map(|(at, r)| Some((*ids.get(at as usize)?, r))).collect::<Option<_>>();
                return match edits { Some(e) => self.apply(Op::Edit(t, e)), None => corrupt(format!("missing row in {t}")) };
            }
            Op::Edit(t, edits) => {
                self.written += edits.len();
                let Some(rows) = self.rows.get_mut(&t) else { return corrupt(format!("no rows in {t}")) };
                for (id, r) in edits {
                    let old = match r { Some(r) => rows.set((r, id), by_id), None => rows.remove(&(Rc::from([]), id), by_id) };
                    if old.is_none() { return corrupt(format!("no row {id} in {t}")) }
                }
            }
            Op::Next(t, next) => self.next(&t, next)?,
        }
        Ok(())
    }
    fn table(&mut self, t: &str) -> Res<&mut Table> { self.schema.db.tables.get_mut(t).map_or_else(|| corrupt(format!("no table {t}")), |t| Ok(Rc::make_mut(t))) }
    fn next(&mut self, t: &str, next: Vec<i64>) -> Res<()> {
        let m = self.table(t)?;
        if next.len() != m.cols.len() { return corrupt(format!("wrong number of columns for {t}")) }
        for (c, n) in m.cols.iter_mut().zip(next) { c.next = n }
        Ok(())
    }
    fn record(&mut self, payload: &[u8]) -> Res<()> {
        let (mut r, mut ops) = (In(payload), vec![]);
        while !r.0.is_empty() { if r.op(&mut ops).is_none() { return corrupt("unreadable operation") } }
        ops.into_iter().try_for_each(|o| self.apply(o))
    }
    fn finish(&mut self) -> Res<Db> {
        for (t, rows) in std::mem::take(&mut self.rows) {
            let m = self.table(&t)?;
            if rows.rows().any(|r| r.len() != m.cols.len()) { return corrupt(format!("a row of {t} has the wrong width")) }
            m.rows = rows;
            if let Err(e) = m.rebuild() { return corrupt(&e.message) }
        }
        Ok(self.schema.db.clone())
    }
    /// The schema statements that still matter: those connected, by shared names, to something that exists.
    fn needed(&self, db: &Db) -> Vec<String> {
        let plain = |s: &String| s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$');
        if !self.names.iter().all(plain) || self.ddl.iter().any(|s| s.contains("U&") || s.contains("u&")) { return self.ddl.clone() }
        let uses: Vec<Vec<&String>> = self.ddl.iter().map(|s| s.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$')).flat_map(|w| [self.names.get(w), self.names.get(&w.to_uppercase())]).flatten().collect()).collect();
        let mut live: HashSet<&String> = db.tables.keys().chain(db.views.keys()).collect();
        let mut keep: Vec<bool> = uses.iter().map(Vec::is_empty).collect();
        loop {
            let mut more = false;
            for (k, u) in keep.iter_mut().zip(&uses) { if !*k && u.iter().any(|n| live.contains(n)) { *k = true; more = true; live.extend(u) } }
            if !more { return self.ddl.iter().zip(keep).filter(|d| d.1).map(|d| d.0.clone()).collect() }
        }
    }
}

/// The payload of a whole record that starts here.
fn record_at(b: &[u8], p: usize) -> Option<&[u8]> {
    let h = b.get(p..p + HEAD)?;
    let word = |i: usize| u32::from_le_bytes(h[i..i + 4].try_into().unwrap());
    if crc(&h[..8]) != word(8) { return None }
    let n = usize::try_from(u64::from_le_bytes(h[..8].try_into().unwrap())).ok()?;
    let body = b.get(p + HEAD..(p + HEAD).checked_add(n)?)?;
    (crc(body) == word(12)).then_some(body)
}
/// Splits the file into payloads. Returns them and the length of the good part.
fn records(b: &[u8]) -> Res<(Vec<&[u8]>, usize)> {
    let (mut p, mut out) = (HEAD, vec![]);
    while p < b.len() {
        let Some(h) = b.get(p..p + HEAD) else { break };
        let word = |i: usize| u32::from_le_bytes(h[i..i + 4].try_into().unwrap());
        // A bad record with a good one after it is damage. At the end it is a commit that the power
        // cut short: a file may have grown before the data arrived, or only parts of it did
        let bad = || if (p + 1..b.len()).any(|q| record_at(b, q).is_some()) { corrupt(format!("bad record at byte {p}")) } else { Ok(()) };
        if crc(&h[..8]) != word(8) { bad()?; break }
        let n = u64::from_le_bytes(h[..8].try_into().unwrap()) as usize;
        let Some(body) = (p + HEAD).checked_add(n).and_then(|e| b.get(p + HEAD..e)) else { break };
        if crc(body) != word(12) { bad()?; break }
        out.push(body);
        p += HEAD + n;
    }
    Ok((out, p))
}

fn lock(p: &Path, f: &File) -> Res<()> {
    match f.try_lock() {
        Ok(()) => Ok(()),
        Err(TryLockError::WouldBlock) => err("55006", format!("{} is open in another process", p.display())),
        Err(TryLockError::Error(e)) => io(p, Err(e)),
    }
}
fn open_locked(p: &Path) -> Res<File> {
    loop {
        let f = io(p, OpenOptions::new().read(true).write(true).create(true).truncate(false).open(p))?;
        lock(p, &f)?;
        // another process may have swapped in a compacted file between the open and the lock
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let a = io(p, f.metadata())?;
            if !std::fs::metadata(p).is_ok_and(|b| (a.dev(), a.ino()) == (b.dev(), b.ino())) { continue }
        }
        return Ok(f);
    }
}
/// Makes a new or renamed directory entry durable.
fn sync_dir(p: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    { let d = p.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new(".")); File::open(d)?.sync_all()? }
    let _ = p;
    Ok(())
}

impl Store {
    /// Opens or creates a database file. Also returns how many bytes of an unfinished commit were dropped.
    pub fn open(path: &Path) -> Res<(Store, Db, u64)> {
        // a symbolic link keeps pointing at the database when it is compacted
        let path: PathBuf = std::fs::canonicalize(path).unwrap_or_else(|_| path.into());
        let mut file = open_locked(&path)?;
        let mut b = vec![];
        io(&path, file.read_to_end(&mut b))?;
        if b.len() < HEAD && MAGIC.starts_with(&b) {
            io(&path, file.seek(SeekFrom::Start(0)).and_then(|_| file.write_all(MAGIC)).and_then(|_| file.sync_all()).and_then(|_| sync_dir(&path)))?;
            return Ok((Store { file, len: HEAD as u64, broken: false }, Db::default(), 0));
        }
        if b.starts_with(MAGIC1) {
            // one byte, so it cannot be half done; nothing newer is written before it
            io(&path, file.seek(SeekFrom::Start(0)).and_then(|_| file.write_all(MAGIC)).and_then(|_| file.sync_all()))?;
        } else if !b.starts_with(MAGIC) {
            return err("58030", format!("{} is not a slopsql database{}", path.display(), if b.starts_with(b"slopsql db v") { " of this version" } else { "" }));
        }
        let (recs, good) = records(&b)?;
        let mut l = Loader::new();
        for r in recs { l.record(r)? }
        let db = l.finish()?;
        let lost = (b.len() - good) as u64;
        if lost > 0 { io(&path, file.set_len(good as u64).and_then(|_| file.sync_all()))? }
        let mut store = Store { file, len: good as u64, broken: false };
        let live: usize = db.tables.values().map(|t| t.rows.len()).sum();
        let ddl = l.needed(&db);
        if l.written > 2 * live + 1000 || l.ddl.len() > 2 * ddl.len() + 100 {
            // only housekeeping: if it fails, the old file is still complete
            if let Ok(s) = Self::compact(&path, &store.file, &db, ddl) { store = s }
        }
        Ok((store, db, lost))
    }
    /// Writes the current state to a new file, checks it, and swaps it in.
    fn compact(path: &Path, old: &File, db: &Db, ddl: Vec<String>) -> Res<Store> {
        let mut ops: Vec<Op> = ddl.into_iter().map(Op::Ddl).collect();
        ops.extend(db.tables.iter().map(|(n, t)| t.snapshot(n)));
        let rec = Out::record(&ops);
        let mut l = Loader::new();
        l.record(&rec[HEAD..])?;
        if !same(&l.finish()?, db) { return corrupt("compaction would change it") }
        let mut tmp = path.as_os_str().to_owned();
        tmp.push(".compact");
        let tmp = PathBuf::from(tmp);
        let _ = std::fs::remove_file(&tmp);
        let write = || -> Res<Store> {
            let mut file = io(&tmp, OpenOptions::new().read(true).write(true).create_new(true).open(&tmp))?;
            lock(&tmp, &file)?;
            io(&tmp, old.metadata().and_then(|m| file.set_permissions(m.permissions())))?;
            io(&tmp, file.write_all(MAGIC).and_then(|_| file.write_all(&rec)).and_then(|_| file.sync_all()))?;
            io(path, std::fs::rename(&tmp, path))?;
            Ok(Store { file, len: (HEAD + rec.len()) as u64, broken: false })
        };
        let mut s = write().inspect_err(|_| { let _ = std::fs::remove_file(&tmp); })?;
        // the swap happened; if it may not be durable, later commits must not pretend to be
        s.broken = sync_dir(path).is_err();
        Ok(s)
    }
    /// Appends one transaction and waits until it is on disk.
    pub fn commit(&mut self, ops: &[Op]) -> Res<()> {
        let rec = Out::record(ops);
        let r = self.file.seek(SeekFrom::Start(self.len)).and_then(|_| self.file.write_all(&rec)).and_then(|_| self.file.sync_data());
        if let Err(e) = r {
            self.broken = true;
            let _ = self.file.set_len(self.len).and_then(|_| self.file.sync_all());
            return err("58030", format!("could not save: {e}. Reopen the database to continue from the last saved commit"));
        }
        self.len += rec.len() as u64;
        Ok(())
    }
}

/// Same names, columns, counters and rows?
fn same(a: &Db, b: &Db) -> bool {
    let bytes = |d: &Db| { let mut o = Out::default(); for (n, t) in &d.tables { o.ops(&[t.snapshot(n)]); for c in &t.cols { o.s(&format!("{c:?}")) } o.s(&format!("{:?}{:?}{:?}", t.checks, t.foreign, t.cols.len())); for u in t.uniques.iter().chain(&t.indexes) { o.s(&format!("{} {:?} {} {}", u.name, u.cols, u.primary, u.index)) } } o.0 };
    a.views.keys().eq(b.views.keys()) && bytes(a) == bytes(b)
}

impl Table {
    pub(super) fn snapshot(&self, name: &str) -> Op { Op::Rows(name.into(), self.nexts(), self.rows.clone()) }
}
