//! slopsql and SQLite take turns on one database file. SQLite checks the file after every turn of
//! slopsql's, and both must always see the same rows in tables and indexes.
//!
//!   cd tools/interop && cargo run --release [files] [seed]
//!   ... crash [kills]      kills writers in the middle of things; the other side recovers the file
//!   ... share [rounds]     processes of both kinds add to one counter at the same time
//!   ... damage [files]     slopsql must report damaged files, not crash or hang
use rusqlite::types::{Value, ValueRef};
use rusqlite::{params_from_iter, Connection};
use slopsql::sqlite::{compare_keys, decode, encode, Cell, Collation, File, Part};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

struct Rng(u64);
impl Rng { fn n(&mut self, n: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 9) % n } }
type Rows = BTreeMap<i64, Vec<Cell>>;
/// The indexes of `t (a, b, c)`: columns and how they are ordered.
fn indexes() -> Vec<(&'static str, Vec<usize>, Vec<Part>)> {
    let p = |collation, desc| Part { collation, desc };
    vec![("i1", vec![0], vec![p(Collation::Binary, false)]), ("i2", vec![1, 0], vec![p(Collation::NoCase, true), p(Collation::Binary, false)]), ("i3", vec![2, 1, 0], vec![p(Collation::Rtrim, false), p(Collation::Binary, true), p(Collation::Binary, false)])]
}
const MAKE: &str = "CREATE TABLE t (a, b, c); CREATE INDEX i1 ON t (a); CREATE INDEX i2 ON t (b COLLATE NOCASE DESC, a); CREATE INDEX i3 ON t (c COLLATE RTRIM, b DESC, a)";

fn value(r: &mut Rng, big: u64) -> Cell {
    let n = match r.n(30) { 0 => r.n(big), 1..4 => r.n(300), _ => r.n(20) } as usize;
    match r.n(9) {
        0 => Cell::Null,
        1 | 2 => Cell::Int(r.n(200) as i64 - 100),
        3 => Cell::Int((r.n(u64::MAX) << 9 | r.n(512)) as i64 >> r.n(64)),
        4 => Cell::Real([0.5, -0.5, 1e300, 9007199254740993.0, 3.0, 9223372036854775808.0, -1e-9][r.n(7) as usize]),
        5 => Cell::Blob((0..n).map(|_| r.n(256) as u8).collect()),
        _ => Cell::Text((0..n).map(|_| b"aAbB \xc3"[r.n(5) as usize]).collect()),
    }
}
fn to_lite(c: &Cell) -> Value { match c { Cell::Null => Value::Null, Cell::Int(i) => Value::Integer(*i), Cell::Real(f) => Value::Real(*f), Cell::Text(t) => Value::Text(String::from_utf8_lossy(t).into_owned()), Cell::Blob(b) => Value::Blob(b.to_vec()) } }
fn from_lite(v: ValueRef) -> Cell { match v { ValueRef::Null => Cell::Null, ValueRef::Integer(i) => Cell::Int(i), ValueRef::Real(f) => Cell::Real(f), ValueRef::Text(t) => Cell::Text(t.into()), ValueRef::Blob(b) => Cell::Blob(b.into()) } }

fn check_lite(c: &Connection, want: &Rows, at: &str) {
    let ok: Vec<String> = c.prepare("PRAGMA integrity_check").unwrap().query_map([], |r| r.get(0)).unwrap().map(|x| x.unwrap()).collect();
    assert_eq!(ok, ["ok"], "{at}: integrity");
    let mut s = c.prepare("SELECT rowid, a, b, c FROM t NOT INDEXED ORDER BY rowid").unwrap();
    let got: Rows = s.query_map([], |r| Ok((r.get(0)?, (1..4).map(|i| from_lite(r.get_ref(i).unwrap())).collect()))).unwrap().map(|x| x.unwrap()).collect();
    assert!(got == *want, "{at}: SQLite sees other rows");
}
fn check_slop(f: &mut File, want: &Rows, at: &str) {
    let schema = f.schema().unwrap();
    let root = |n: &str| schema.iter().find(|e| e.name == n).unwrap().root;
    let mut got = Rows::new();
    f.scan(root("t"), &mut |id, r| { let mut c = decode(r)?; c.resize(3, Cell::Null); got.insert(id, c); Ok(true) }).unwrap_or_else(|e| panic!("{at}: {e}"));
    assert!(got == *want, "{at}: slopsql sees other rows");
    for (name, cols, parts) in indexes() {
        let mut keys = vec![];
        f.scan_index(root(name), &mut |k| { keys.push(decode(k)?); Ok(true) }).unwrap_or_else(|e| panic!("{at}: {e}"));
        assert!(keys.windows(2).all(|w| compare_keys(&w[0], &w[1], &parts).is_lt()), "{at}: {name} out of order");
        let mut all: Vec<Vec<Cell>> = want.iter().map(|(id, r)| cols.iter().map(|c| r[*c].clone()).chain([Cell::Int(*id)]).collect()).collect();
        all.sort_by(|x, y| compare_keys(x, y, &parts));
        assert!(keys.len() == all.len() && keys.iter().zip(&all).all(|(x, y)| compare_keys(x, y, &parts).is_eq()), "{at}: {name} has other keys");
    }
}

fn change_slop(f: &mut File, rows: &mut Rows, r: &mut Rng, big: u64, n: u64) {
    let schema = f.schema().unwrap();
    let root = |n: &str| schema.iter().find(|e| e.name == n).unwrap().root;
    let t = root("t");
    for _ in 0..n {
        let id = pick(rows, r);
        let old = f.get(t, id).unwrap().map(|b| { let mut c = decode(&b).unwrap(); c.resize(3, Cell::Null); c });
        assert_eq!(old.as_ref(), rows.get(&id));
        let new = (r.n(10) < if rows.len() > 3000 { 3 } else { 6 }).then(|| (0..3).map(|_| value(r, big)).collect::<Vec<_>>());
        for (name, cols, parts) in indexes() {
            let key = |r: &[Cell]| -> Vec<Cell> { cols.iter().map(|c| r[*c].clone()).chain([Cell::Int(id)]).collect() };
            if let Some(o) = &old { assert!(f.delete_key(root(name), &key(o), &parts).unwrap(), "{name}: key missing"); assert!(!f.delete_key(root(name), &key(o), &parts).unwrap()) }
            if let Some(n) = &new { assert!(f.insert_key(root(name), &key(n), &parts).unwrap()) }
        }
        match new {
            Some(n) => { f.insert(t, id, &encode(&n, f.old_records())).unwrap(); rows.insert(id, n); }
            None => { assert_eq!(f.delete(t, id).unwrap(), old.is_some()); rows.remove(&id); }
        }
    }
}
fn change_lite(c: &Connection, rows: &mut Rows, r: &mut Rng, big: u64, n: u64) {
    for _ in 0..n {
        let id = pick(rows, r);
        if r.n(10) < if rows.len() > 3000 { 3 } else { 6 } {
            let v: Vec<Cell> = (0..3).map(|_| value(r, big)).collect();
            c.prepare_cached("INSERT OR REPLACE INTO t (rowid, a, b, c) VALUES (?, ?, ?, ?)").unwrap().execute(params_from_iter([Value::Integer(id)].into_iter().chain(v.iter().map(to_lite)))).unwrap();
            rows.insert(id, v);
        } else { c.prepare_cached("DELETE FROM t WHERE rowid = ?").unwrap().execute([id]).unwrap(); rows.remove(&id); }
    }
}
fn pick(rows: &Rows, r: &mut Rng) -> i64 {
    let last = rows.keys().last().map_or(0, |k| *k);
    match r.n(12) { 0..4 => last.saturating_add(1), 4..9 => rows.range(r.n(last.max(1) as u64) as i64..).next().map_or(1, |x| *x.0), 9 => -(r.n(1000) as i64), 10 if r.n(20) == 0 => [i64::MAX, i64::MIN][r.n(2) as usize], _ => r.n(5000) as i64 }
}

fn one(path: &Path, r: &mut Rng, name: &str) {
    for e in ["", "-journal", "-wal", "-shm"] { let _ = std::fs::remove_file(format!("{}{e}", path.display())); }
    let size = 512u64 << r.n(8);
    let (vacuum, wal, old, secure) = (r.n(3), r.n(4) == 0, r.n(5) == 0, r.n(6) == 0);
    let big = [3000, 20000, 200000][r.n(3) as usize];
    let at = format!("{name}: page size {size}, auto_vacuum {vacuum}, wal {wal}, legacy {old}, values to {big}");
    let mut rows = Rows::new();
    if r.n(4) > 0 {
        let c = Connection::open(path).unwrap();
        c.execute_batch(&format!("PRAGMA page_size = {size}; PRAGMA auto_vacuum = {vacuum}; {} {}", if wal { "PRAGMA journal_mode = WAL;" } else { "" }, if old { "" } else { MAKE })).unwrap();
        if old { c.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_LEGACY_FILE_FORMAT, true).unwrap(); c.execute_batch("VACUUM").unwrap(); c.execute_batch(&MAKE.replace(" DESC", "")).unwrap(); }
        if old { drop(c); return }
    } else {
        // slopsql makes the file
        let mut f = File::open(path).unwrap();
        f.begin_write().unwrap();
        for s in MAKE.split("; ") { let w: Vec<&str> = s.split(' ').collect(); f.create(&w[1].to_lowercase(), w[2], if w[1] == "TABLE" { w[2] } else { w[4] }, Some(s)).unwrap(); }
        f.commit().unwrap();
    }
    let mut keep = File::open(path).unwrap();
    for turn in 0..1 + r.n(25) {
        let at = format!("{at}, turn {turn}");
        let n = [1, 5, 50, 1000][r.n(4) as usize];
        if r.n(2) == 0 {
            // sometimes a connection that has cached pages from before SQLite's last turn
            let mut own = None;
            if r.n(2) == 0 { own = Some(File::open(path).unwrap()) }
            let f = own.as_mut().unwrap_or(&mut keep);
            f.begin_write().unwrap_or_else(|e| panic!("{at}: {e}"));
            let before = rows.clone();
            change_slop(f, &mut rows, r, big, n);
            if r.n(4) == 0 { f.rollback().unwrap(); rows = before } else { f.commit().unwrap_or_else(|e| panic!("{at}: {e}")) }
            check_slop(f, &rows, &at);
            f.end().unwrap();
        } else {
            let c = Connection::open(path).unwrap();
            if secure { c.execute_batch("PRAGMA secure_delete = ON").unwrap() }
            c.execute_batch("BEGIN").unwrap();
            change_lite(&c, &mut rows, r, big, n);
            c.execute_batch("COMMIT").unwrap();
            if r.n(6) == 0 { c.execute_batch(if r.n(2) == 0 { "VACUUM" } else { "REINDEX" }).unwrap() }
            // leave the WAL for slopsql to find
            if wal && r.n(2) == 0 { c.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE, true).unwrap(); }
        }
        // slopsql's view first, while there may be a WAL
        keep.begin_read().unwrap_or_else(|e| panic!("{at}: {e}"));
        check_slop(&mut keep, &rows, &at);
        keep.end().unwrap();
        check_lite(&Connection::open(path).unwrap(), &rows, &at);
    }
}

/// Transactions of 2, 200 or 1000 rows, each with the next number, reported once committed.
fn writer(kind: &str, path: &str, seed: u64) {
    use std::io::Write;
    let mut r = Rng(seed | 1);
    let mut said = std::io::stdout();
    if kind == "slopsql" {
        let mut f = File::open(path).unwrap();
        loop {
            f.begin_write().unwrap();
            let s = f.schema().unwrap();
            let (t, i) = (s[0].root, s[1].root);
            let n = f.last_rowid(t).unwrap().unwrap() / 1000 + 1;
            for k in 0..[2, 200, 1000][r.n(3) as usize] {
                let v = vec![Cell::Null, Cell::Int(if k % 2 == 0 { k + 1 } else { -k }), Cell::Text(vec![b'x'; r.n(60) as usize * r.n(20) as usize].into())];
                f.insert(t, n * 1000 + k, &encode(&v, false)).unwrap();
                f.insert_key(i, &[v[1].clone(), Cell::Int(n * 1000 + k)], &[Part::default()]).unwrap();
            }
            f.commit().unwrap();
            f.end().unwrap();
            writeln!(said, "{n}").unwrap();
        }
    }
    let c = Connection::open(path).unwrap();
    loop {
        c.execute_batch("BEGIN IMMEDIATE").unwrap();
        let n: i64 = c.query_row("SELECT MAX(id) / 1000 + 1 FROM t", [], |r| r.get(0)).unwrap();
        for k in 0..[2, 200, 1000][r.n(3) as usize] { c.prepare_cached("INSERT INTO t VALUES (?, ?, ?)").unwrap().execute((n * 1000 + k, if k % 2 == 0 { k + 1 } else { -k }, "x".repeat(r.n(60) as usize * r.n(20) as usize))).unwrap(); }
        c.execute_batch("COMMIT").unwrap();
        writeln!(said, "{n}").unwrap();
    }
}
fn crash(dir: &Path, kills: u64, seed: u64) {
    let path = dir.join(format!("crash{seed}.db"));
    let me = std::env::current_exe().unwrap();
    let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let (mut hot, mut wals) = (0, 0);
    for k in 0..kills {
        if k % 40 == 0 {
            for e in ["", "-journal", "-wal", "-shm"] { let _ = std::fs::remove_file(format!("{}{e}", path.display())); }
            let c = Connection::open(&path).unwrap();
            if k % 80 == 40 { c.execute_batch("PRAGMA journal_mode = WAL").unwrap() }
            c.execute_batch(&format!("PRAGMA page_size = {}; CREATE TABLE t (id INTEGER PRIMARY KEY, n, s); CREATE INDEX i ON t (n); INSERT INTO t VALUES (1000, 0, '')", 512 << r.n(6))).unwrap();
        }
        // rows are stored with a NULL where the primary key goes, so slopsql's rows have one too
        let kind = ["slopsql", "sqlite"][r.n(2) as usize];
        let mut child = std::process::Command::new(&me).args(["writer", kind, path.to_str().unwrap(), &r.n(1 << 40).to_string()]).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().unwrap();
        std::thread::sleep(std::time::Duration::from_micros(2000 + r.n(60_000)));
        child.kill().unwrap();
        let o = child.wait_with_output().unwrap();
        assert!(o.stderr.is_empty(), "kill {k}, {kind}: {}", String::from_utf8_lossy(&o.stderr));
        let said = String::from_utf8_lossy(&o.stdout).lines().last().and_then(|l| l.parse::<i64>().ok()).unwrap_or(0);
        let full = |e: &str| std::fs::metadata(format!("{}{e}", path.display())).is_ok_and(|m| m.len() > 0) as u64;
        hot += full("-journal");
        wals += full("-wal");
        // either side may have to clean up
        if r.n(2) == 0 {
            let mut f = File::open(&path).unwrap();
            f.begin_read().unwrap_or_else(|e| panic!("kill {k}, {kind}: {e}"));
            let root = f.schema().unwrap()[0].root;
            assert!(f.last_rowid(root).unwrap().unwrap() / 1000 >= said, "kill {k}, {kind}: a commit was lost");
            f.end().unwrap();
        }
        let c = Connection::open(&path).unwrap();
        let ok: String = c.query_row("PRAGMA integrity_check", [], |r| r.get(0)).unwrap();
        let last: i64 = c.query_row("SELECT MAX(id) / 1000 FROM t", [], |r| r.get(0)).unwrap();
        let groups: i64 = c.query_row("SELECT COUNT(DISTINCT id / 1000) FROM t", [], |r| r.get(0)).unwrap();
        assert!(ok == "ok" && last >= said && groups == last, "kill {k}, {kind}: {ok}; {said} confirmed, {last} found, {groups} groups");
        let torn: i64 = c.query_row("SELECT COUNT(*) FROM (SELECT COUNT(*) AS n FROM t WHERE id > 1000 GROUP BY id / 1000) WHERE n NOT IN (2, 200, 1000)", [], |r| r.get(0)).unwrap();
        assert_eq!(torn, 0, "kill {k}, {kind}: part of a transaction");
    }
    println!("{kills} kills: no confirmed commit lost, none half done; {hot} left a journal, {wals} a WAL");
}
fn adder(kind: &str, path: &str, rounds: u64) {
    if kind == "slopsql" {
        let mut f = File::open(path).unwrap();
        for _ in 0..rounds {
            loop {
                match f.begin_write() { Err(slopsql::sqlite::Error::Busy) => { f.end().unwrap(); std::thread::sleep(std::time::Duration::from_micros(300)); continue } r => r.unwrap() }
                let root = f.schema().unwrap()[0].root;
                let Cell::Int(n) = decode(&f.get(root, 1).unwrap().unwrap()).unwrap()[1] else { panic!() };
                f.insert(root, 1, &encode(&[Cell::Null, Cell::Int(n + 1)], false)).unwrap();
                let r = f.commit();
                f.end().unwrap();
                match r { Err(slopsql::sqlite::Error::Busy) => continue, r => r.unwrap() }
                break;
            }
        }
        return;
    }
    let c = Connection::open(path).unwrap();
    c.busy_timeout(std::time::Duration::from_secs(60)).unwrap();
    for _ in 0..rounds { c.execute("UPDATE t SET n = n + 1", []).unwrap(); }
}
fn share(dir: &Path, rounds: u64) {
    let path = dir.join("share.db");
    let _ = std::fs::remove_file(&path);
    Connection::open(&path).unwrap().execute_batch("CREATE TABLE t (id INTEGER PRIMARY KEY, n); INSERT INTO t VALUES (1, 0)").unwrap();
    let me = std::env::current_exe().unwrap();
    let all: Vec<_> = (0..6).map(|i| std::process::Command::new(&me).args(["adder", ["slopsql", "sqlite"][i % 2], path.to_str().unwrap(), &rounds.to_string()]).spawn().unwrap()).collect();
    for mut c in all { assert!(c.wait().unwrap().success()) }
    let c = Connection::open(&path).unwrap();
    let (n, ok): (i64, String) = (c.query_row("SELECT n FROM t", [], |r| r.get(0)).unwrap(), c.query_row("PRAGMA integrity_check", [], |r| r.get(0)).unwrap());
    assert_eq!((n as u64, &ok[..]), (6 * rounds, "ok"));
    println!("3 slopsql and 3 SQLite processes, {rounds} additions each: none lost");
}
fn damage(dir: &Path, files: u64, seed: u64) {
    let (path, bad) = (dir.join(format!("good{seed}.db")), dir.join(format!("bad{seed}.db")));
    let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let (mut told, mut fine) = (0, 0);
    for k in 0..files {
        if k % 200 == 0 {
            for p in [&path, &bad] { for e in ["", "-journal", "-wal"] { let _ = std::fs::remove_file(format!("{}{e}", p.display())); } }
            let c = Connection::open(&path).unwrap();
            c.execute_batch(&format!("PRAGMA page_size = {}; PRAGMA auto_vacuum = {}; {MAKE}", 512 << r.n(4), r.n(2))).unwrap();
            change_lite(&c, &mut Rows::new(), &mut r, 4000, 600);
        }
        let mut b = std::fs::read(&path).unwrap();
        for _ in 0..1 + r.n(6) {
            let i = match r.n(4) { 0 => r.n(100), 1 => r.n(b.len() as u64 / 512) * 512 + r.n(16), _ => r.n(b.len() as u64) } as usize;
            b[i] = match r.n(3) { 0 => 0, 1 => 255, _ => r.n(256) as u8 };
        }
        if r.n(10) == 0 { b.truncate(r.n(b.len() as u64) as usize) }
        std::fs::write(&bad, &b).unwrap();
        let start = std::time::Instant::now();
        let mut f = File::open(&bad).unwrap();
        let run = |f: &mut File, r: &mut Rng| -> Result<(), slopsql::sqlite::Error> {
            f.begin_read()?;
            let s = f.schema()?;
            for e in &s { if e.root > 0 { if e.kind == "table" { f.scan(e.root, &mut |_, b| decode(b).map(|_| true))? } else { f.scan_index(e.root, &mut |b| decode(b).map(|_| true))? } } }
            f.begin_write()?;
            for e in &s {
                if e.kind == "table" { for _ in 0..30 { let id = r.n(900) as i64; if r.n(2) == 0 { f.insert(e.root, id, &encode(&[value(r, 3000)], false))?; } else { f.delete(e.root, id)?; } } }
                else if e.kind == "index" { for _ in 0..10 { f.insert_key(e.root, &[value(r, 3000), Cell::Int(1)], &[])?; } }
            }
            if r.n(4) == 0 { f.drop("t")?; }
            f.commit()
        };
        match run(&mut f, &mut r) { Ok(()) => fine += 1, Err(slopsql::sqlite::Error::Corrupt(_) | slopsql::sqlite::Error::Stranger | slopsql::sqlite::Error::Unsupported(_)) => told += 1, Err(e) => panic!("file {k}: {e}") }
        assert!(start.elapsed().as_secs() < 5, "file {k} took {:?}", start.elapsed());
    }
    println!("{files} damaged files: {told} reported, {fine} usable anyway, no crash");
}

fn main() {
    let word = |i: usize| std::env::args().nth(i).unwrap_or_default();
    let num = |i: usize, d: u64| word(i).parse().unwrap_or(d);
    let dir = std::env::temp_dir().join(format!("interop{}", std::process::id()));
    match &word(1)[..] {
        "writer" => return writer(&word(2), &word(3), num(4, 1)),
        "adder" => return adder(&word(2), &word(3), num(4, 1)),
        _ => std::fs::create_dir_all(&dir).unwrap(),
    }
    match &word(1)[..] {
        "crash" => { crash(&dir, num(2, 200), num(3, 1)); let _ = std::fs::remove_dir_all(&dir); return }
        "share" => { share(&dir, num(2, 200)); let _ = std::fs::remove_dir_all(&dir); return }
        "damage" => { damage(&dir, num(2, 1000), num(3, 1)); let _ = std::fs::remove_dir_all(&dir); return }
        _ => {}
    }
    let (files, seed) = (num(1, 200), num(2, 1));
    let path = dir.join(format!("{seed}.db"));
    for i in 0..files { one(&path, &mut Rng((seed * 1_000_003 + i).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1), &format!("file {i} of seed {seed}")) }
    println!("{files} files: same rows on both sides, integrity ok");
    let _ = std::fs::remove_dir_all(&dir);
}
