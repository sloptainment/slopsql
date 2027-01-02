//! What happens when the disk, the power or the files fail, for slopsql and for SQLite.
//!
//!   cargo run --release --bin torture power [rounds] [seed]      the power goes out: writes since the last
//!                                                          sync of a file may be lost, in any order or torn
//!   ... faults [rounds] [seed]     a write, sync, read, truncate or delete fails, once or from then on
//!   ... journals [rounds] [seed]   a journal or WAL is damaged; both must recover the same
//!   ... files [rounds] [seed]      SQL on damaged files: no crash, no hang
//!
//! The first two put `shim/shim.c` between the program and the C library, which takes `cc` and Linux.
use rusqlite::Connection;
use slopsql::lite::Conn;
use std::collections::{BTreeMap, HashMap};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

struct Rng(u64);
impl Rng {
    fn new(s: u64) -> Rng { let mut r = Rng(s.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1); for _ in 0..8 { r.n(2); } r }
    fn n(&mut self, n: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 9) % n }
}
fn beside(p: &Path, s: &str) -> PathBuf { let mut n = p.as_os_str().to_owned(); n.push(s); n.into() }
fn clear(p: &Path) { for s in ["", "-journal", "-wal", "-shm"] { let _ = std::fs::remove_file(beside(p, s)); } }
fn copy(from: &Path, to: &Path) { clear(to); for s in ["", "-journal", "-wal"] { if beside(from, s).exists() { std::fs::copy(beside(from, s), beside(to, s)).unwrap(); } } }

enum Db { Ours(Box<Conn>), Theirs(Connection) }
impl Db {
    fn open(engine: &str, p: &Path) -> Result<Db, String> {
        if engine == "slopsql" { let mut c = Conn::open(p).map_err(|e| e.to_string())?; c.set_patience(Duration::from_secs(5)); Ok(Db::Ours(Box::new(c))) } else { let c = Connection::open(p).map_err(|e| e.to_string())?; let _ = c.busy_timeout(Duration::from_secs(5)); Ok(Db::Theirs(c)) }
    }
    fn run(&mut self, sql: &str) -> Result<(), String> { match self { Db::Ours(c) => c.execute(sql).map(|_| ()).map_err(|e| e.to_string()), Db::Theirs(c) => c.execute_batch(sql).map_err(|e| e.to_string()) } }
    fn rows(&mut self, sql: &str) -> Result<Vec<String>, String> {
        match self {
            Db::Ours(c) => c.query(sql, &[]).map(|o| o.rows.iter().map(|r| format!("{r:?}")).collect()).map_err(|e| e.to_string()),
            Db::Theirs(c) => { let mut s = c.prepare(sql).map_err(|e| e.to_string())?; let n = s.column_count(); let v = s.query_map([], |r| Ok((0..n).map(|i| format!("{:?}", r.get_ref(i).unwrap())).collect::<Vec<_>>().join("|"))).map_err(|e| e.to_string())?.collect::<Result<Vec<_>, _>>().map_err(|e| e.to_string()); v }
        }
    }
}

fn make(p: &Path, r: &mut Rng, wal: bool) {
    clear(p);
    let c = Connection::open(p).unwrap();
    c.execute_batch(&format!("PRAGMA page_size = {}; PRAGMA auto_vacuum = {}; PRAGMA journal_mode = {}; PRAGMA synchronous = OFF; CREATE TABLE t (id INTEGER PRIMARY KEY, v INT, pad); CREATE INDEX tv ON t (v); CREATE INDEX tp ON t (pad); CREATE TABLE state (n INT, cnt INT, sum INT, len INT); WITH RECURSIVE k (i) AS (SELECT 1 UNION ALL SELECT i + 1 FROM k WHERE i < {}) INSERT INTO t SELECT i, i * 7919 % 1000, substr(hex(i * 104729) || hex(zeroblob(200)), 1, i * 31 % 300) FROM k; INSERT INTO state SELECT 0, count(*), total(v), total(length(pad)) FROM t;",
        [512, 1024, 4096, 4096, 8192][r.n(5) as usize], r.n(3), if wal { "WAL" } else { "DELETE" }, [10, 200, 1500][r.n(3) as usize])).unwrap();
}
/// Transactions that leave a summary of the table, and a line for each one that is confirmed.
fn child(engine: &str, p: &Path, seed: u64, n: u64) {
    let mut r = Rng::new(seed);
    let say = |s: String| { let mut o = std::io::stdout().lock(); let _ = o.write_all(s.as_bytes()); let _ = o.flush(); };
    let mut db = loop { match Db::open(engine, p) { Ok(d) => break d, Err(e) => { say(format!("o {e}\n")); if r.n(20) == 0 { return } } } };
    let big = r.n(4) == 0;
    for i in 1..=n {
        let mut go = || -> Result<(), String> {
            db.run("BEGIN IMMEDIATE")?;
            for _ in 0..1 + r.n(if big { 60 } else { 6 }) {
                let (id, v, l) = (r.n(3000), r.n(1000), if r.n(20) == 0 { r.n(9000) } else { r.n(300) });
                let pad = format!("substr(hex({}) || hex(zeroblob({})), 1, {l})", r.n(1 << 40), l / 2 + 1);
                db.run(&match r.n(8) { 0..4 => format!("INSERT OR REPLACE INTO t VALUES ({id}, {v}, {pad})"), 4 | 5 => format!("UPDATE t SET v = {v}, pad = {pad} WHERE id = {id}"), 6 => format!("DELETE FROM t WHERE id BETWEEN {id} AND {}", id + r.n(60)), _ => format!("UPDATE t SET v = v + 1 WHERE v = {v}") })?;
            }
            db.run(&format!("UPDATE state SET (n, cnt, sum, len) = (SELECT {i}, count(*), total(v), total(length(pad)) FROM t)"))?;
            db.run("COMMIT")
        };
        match go() { Ok(()) => say(format!("c {i}\n")), Err(e) => { say(format!("e {i} {}\n", e.replace('\n', " "))); let _ = db.run("ROLLBACK"); } }
    }
    say("end\n".into());
}
/// What a file holds, if it is sound: the number of the last transaction.
fn check(engine: &str, p: &Path) -> Result<i64, String> {
    let c = match Db::open(engine, p)? { Db::Theirs(c) => c, mut o => {
        let v = o.rows("SELECT n, cnt = (SELECT count(*) FROM t), sum = (SELECT total(v) FROM t), len = (SELECT total(length(pad)) FROM t) FROM state")?;
        let n = o.rows("SELECT n FROM state")?;
        if !v[0].ends_with("Int(1), Int(1), Int(1)]") { return Err(format!("half a transaction: {}", v[0])) }
        return Ok(n[0].trim_start_matches("[Int(").trim_end_matches(")]").parse().unwrap());
    } };
    let e = |e: rusqlite::Error| e.to_string();
    let ok: String = c.query_row("PRAGMA integrity_check", [], |r| r.get(0)).map_err(e)?;
    if ok != "ok" { return Err(ok) }
    let (n, a): (i64, bool) = c.query_row("SELECT n, cnt = (SELECT count(*) FROM t) AND sum = (SELECT total(v) FROM t) AND len = (SELECT total(length(pad)) FROM t) FROM state", [], |r| Ok((r.get(0)?, r.get(1)?))).map_err(e)?;
    if !a { return Err("half a transaction".into()) }
    Ok(n)
}

fn shim(dir: &Path) -> PathBuf {
    let so = dir.join("shim.so");
    let ok = Command::new("cc").args(["-O2", "-shared", "-fPIC", "-U_FORTIFY_SOURCE", "-o"]).arg(&so).arg(concat!(env!("CARGO_MANIFEST_DIR"), "/shim/shim.c")).arg("-ldl").status().expect("cc").success();
    assert!(ok, "shim.c");
    so
}
fn start(engine: &str, db: &Path, so: &Path, seed: u64, n: u64, env: &[(&str, String)]) -> (String, Option<i32>, String) {
    let mut c = Command::new("timeout");
    c.args(["-s", "KILL", "60"]).arg(std::env::current_exe().unwrap()).args(["child", engine]).arg(db).args([seed.to_string(), n.to_string()]).env("LD_PRELOAD", so).env("SHIM_FOR", db);
    for (k, v) in env { c.env(k, v); }
    let o = c.output().unwrap();
    (String::from_utf8_lossy(&o.stdout).into(), o.status.code(), String::from_utf8_lossy(&o.stderr).into())
}

// ---- power cuts ----

#[derive(Debug)]
struct Step { op: u8, name: String, at: u64, data: Vec<u8> }
fn steps(b: &[u8]) -> Vec<Step> {
    let (mut v, mut i) = (vec![], 0);
    while i < b.len() {
        let op = b[i];
        let l = u32::from_le_bytes(b[i + 1..i + 5].try_into().unwrap()) as usize;
        let name = String::from_utf8_lossy(&b[i + 5..i + 5 + l]).into();
        i += 5 + l;
        let at = u64::from_le_bytes(b[i..i + 8].try_into().unwrap());
        let n = u32::from_le_bytes(b[i + 8..i + 12].try_into().unwrap()) as usize;
        i += 12;
        v.push(Step { op, name, at, data: if op == b'W' || op == b'M' { let d = b[i..i + n].to_vec(); i += n; d } else { vec![] } });
    }
    v
}
/// A file: what is surely on disk, and what may be.
#[derive(Clone, Default)]
struct Inode { sure: Vec<u8>, may: Vec<(u64, Option<Vec<u8>>)> }
impl Inode {
    fn apply(b: &mut Vec<u8>, at: u64, d: &[u8]) { let end = at as usize + d.len(); if b.len() < end { b.resize(end, 0) } b[at as usize..end].copy_from_slice(d) }
    fn settle(&mut self) { for (at, d) in std::mem::take(&mut self.may) { match d { Some(d) => Self::apply(&mut self.sure, at, &d), None => self.sure.resize(at as usize, 0) } } }
    /// After a power cut: each write is there, or not, or some sectors of it are.
    fn after(&self, r: &mut Rng, how: u64) -> Vec<u8> {
        let mut b = self.sure.clone();
        let stop = r.n(self.may.len() as u64 + 1) as usize;
        for (k, (at, d)) in self.may.iter().enumerate() {
            let keep = match how { 0 => false, 1 => true, 2 => k < stop, 3 => k + 1 != stop, _ => r.n(2) == 0 };
            match d {
                None => if keep { b.resize(*at as usize, 0) },
                Some(d) if keep => Self::apply(&mut b, *at, d),
                Some(d) => if r.n(3) == 0 { for (i, s) in d.chunks(512).enumerate() { if r.n(2) == 0 { Self::apply(&mut b, at + i as u64 * 512, s) } } } else if r.n(4) == 0 && b.len() < *at as usize + d.len() {
                    // the file grew, but what was to go there did not make it
                    let from = b.len(); b.resize(*at as usize + d.len(), 0); for x in &mut b[from..] { *x = r.n(256) as u8 }
                },
            }
        }
        b
    }
}
fn power(rounds: u64, seed: u64) -> bool {
    let dir = std::env::temp_dir().join(format!("torture{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let so = shim(&dir);
    let mut fine = true;
    for engine in ["slopsql", "SQLite"].into_iter().filter(|e| std::env::var("ONLY").map_or(true, |o| o == *e)) {
        let (mut cuts, mut bad, mut lost, mut differ) = (0, 0, 0, 0);
        for round in std::env::var("ROUND").ok().and_then(|r| r.parse().ok()).map_or(0..rounds, |r: u64| r..r + 1) {
            let mut r = Rng::new(seed * 1000 + round);
            let (db, log, after) = (dir.join("p.db"), dir.join("log"), dir.join("after.db"));
            let wal = r.n(4) == 0;
            make(&db, &mut r, wal);
            let first: HashMap<String, Vec<u8>> = ["", "-journal", "-wal"].iter().map(|s| beside(&db, s)).filter(|p| p.exists()).map(|p| (p.to_str().unwrap().to_string(), std::fs::read(p).unwrap())).collect();
            let (said, _, err) = start(engine, &db, &so, seed * 77 + round, 12, &[("SHIM_LOG", log.to_str().unwrap().into())]);
            assert!(said.ends_with("end\n"), "{engine} round {round}: {said} {err}");
            let all = steps(&std::fs::read(&log).unwrap());
            if std::env::var("SHOW").is_ok() { for (i, s) in all.iter().enumerate() { println!("{i} {} {} {} {}", s.op as char, s.name.rsplit('/').next().unwrap(), s.at, if s.op == b'M' { String::from_utf8_lossy(&s.data).trim().into() } else { s.data.len().to_string() }) } }
            for _ in 0..40 {
                let cut = r.n(all.len() as u64 + 1) as usize;
                let how = r.n(8);
                // files, and the names they have on disk for sure and now
                let mut files: Vec<Inode> = vec![];
                let mut sure: BTreeMap<String, usize> = BTreeMap::new();
                for (n, b) in &first { sure.insert(n.clone(), files.len()); files.push(Inode { sure: b.clone(), may: vec![] }) }
                let mut now = sure.clone();
                let mut dirs: Vec<(String, Option<usize>)> = vec![];
                let mut told = 0i64;
                for s in &all[..cut] {
                    match s.op {
                        b'C' => { files.push(Inode::default()); now.insert(s.name.clone(), files.len() - 1); dirs.push((s.name.clone(), Some(files.len() - 1))) }
                        b'U' => { now.remove(&s.name); dirs.push((s.name.clone(), None)) }
                        b'W' => if let Some(i) = now.get(&s.name) { files[*i].may.push((s.at, Some(s.data.clone()))) },
                        b'T' => if let Some(i) = now.get(&s.name) { files[*i].may.push((s.at, None)) },
                        b'S' => if let Some(i) = now.get(&s.name) { files[*i].settle() },
                        b'D' => { sure = now.clone(); dirs.clear() }
                        _ => if let Some(n) = String::from_utf8_lossy(&s.data).strip_prefix("c ") { told = n.trim().parse().unwrap() },
                    }
                }
                // changes to the directory arrive in order
                let some = match how { 0 => 0, 1 => dirs.len(), _ => r.n(dirs.len() as u64 + 1) as usize };
                for (n, i) in &dirs[..some] { match i { Some(i) => { sure.insert(n.clone(), *i); } None => { sure.remove(n); } } }
                clear(&after);
                for (n, i) in &sure { std::fs::write(beside(&after, n.strip_prefix(db.to_str().unwrap()).unwrap()), files[*i].after(&mut r, how)).unwrap() }
                cuts += 1;
                let copy_ = dir.join("copy.db");
                copy(&after, &copy_);
                let keep = dir.join("keep.db");
                copy(&after, &keep);
                let (a, b) = (check("SQLite", &after), check("slopsql", &copy_));
                if a.is_ok() && a != b { differ += 1; fine = false; if differ < 4 { println!("{engine} round {round} cut {cut}: SQLite recovers {a:?}, slopsql {b:?}") } }
                match a {
                    Ok(n) if n >= told => {}
                    Ok(n) if n == told - 1 => lost += 1,
                    e => { bad += 1; if engine == "slopsql" { fine = false } if bad < 4 { println!("{engine} round {round} cut {cut} of {} how {how}: confirmed {told}, found {e:?}", all.len()); let to = std::env::temp_dir().join(format!("bad-{engine}-{round}-{cut}.db")); copy(&keep, &to) } }
                }
            }
        }
        println!("{engine}: {cuts} power cuts: {bad} files damaged, {lost} lost the last confirmed commit; slopsql recovers {differ} in another way than SQLite");
    }
    let _ = std::fs::remove_dir_all(&dir);
    fine
}

// ---- failing calls ----

fn faults(rounds: u64, seed: u64) -> bool {
    let dir = std::env::temp_dir().join(format!("torture{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let so = shim(&dir);
    let mut fine = true;
    for engine in ["slopsql", "SQLite"].into_iter().filter(|e| std::env::var("ONLY").map_or(true, |o| o == *e)) {
        let (mut bad, mut crash, mut told, mut runs) = (0, 0, 0, 0);
        for round in 0..rounds {
            let mut r = Rng::new(seed * 1000 + round);
            let db = dir.join("f.db");
            let wal = r.n(4) == 0;
            make(&db, &mut r, wal);
            let reads = r.n(3) == 0;
            let many = match r.n(4) { 0 => 1_000_000, 1 => 1 + r.n(5), _ => 1 };
            let env = [("SHIM_FAIL", (1 + r.n(if reads { 400 } else { 120 })).to_string()), ("SHIM_MANY", many.to_string()), ("SHIM_KIND", r.n(3).to_string()), ("SHIM_READS", (reads as u8).to_string())];
            let (said, code, err) = start(engine, &db, &so, seed * 77 + round, 12, &env);
            runs += 1;
            let mut may = vec![0];
            for l in said.lines() { let mut w = l.split(' '); match (w.next(), w.next().and_then(|n| n.parse::<i64>().ok())) { (Some("c"), Some(n)) => may = vec![n], (Some("e"), Some(n)) => { told += 1; may.push(n) } (Some("o"), _) => told += 1, _ => {} } }
            if code != Some(0) { crash += 1; if engine == "slopsql" { fine = false } if crash < 4 { println!("{engine} round {round} {env:?}: ended with {code:?}\n{}", err.chars().take(600).collect::<String>()) } }
            let (to, twin) = (dir.join("kept.db"), dir.join("twin.db"));
            copy(&db, &to);
            copy(&db, &twin);
            let (a, b) = (check("SQLite", &db), check("slopsql", &twin));
            if !a.as_ref().is_ok_and(|n| may.contains(n)) { bad += 1; if engine == "slopsql" { fine = false } if bad < 4 { println!("{engine} round {round} {env:?}: may be {may:?}, found {a:?}\n{}", said.lines().filter(|l| !l.starts_with('c')).take(4).collect::<Vec<_>>().join("\n")) } }
            else if a != b { bad += 1; fine = false; println!("{engine} round {round}: SQLite finds {a:?}, slopsql {b:?}") }
        }
        println!("{engine}: {runs} runs with failing calls, {told} errors reported: {crash} crashes, {bad} files damaged or wrong");
    }
    let _ = std::fs::remove_dir_all(&dir);
    fine
}

// ---- damaged files ----

fn spoil(b: &mut Vec<u8>, r: &mut Rng) {
    if b.is_empty() { return }
    for _ in 0..1 + r.n(4) {
        let n = b.len() as u64;
        match r.n(7) {
            0 => b.truncate(r.n(n) as usize + 1),
            1 | 2 => { let at = r.n(n) as usize; b[at] ^= 1 << r.n(8) }
            3 => { let at = r.n(n.min(200)) as usize; b[at] = r.n(256) as u8 }
            4 => { let (at, l) = (r.n(n) as usize, r.n(64) as usize + 1); for x in b[at..].iter_mut().take(l) { *x = r.n(256) as u8 } }
            5 => { let (x, y, l) = (r.n(n) as usize / 512 * 512, r.n(n) as usize / 512 * 512, 512.min(b.len())); if x + l <= b.len() && y + l <= b.len() { b.copy_within(x..x + l, y) } }
            _ => { let (at, l) = (r.n(n) as usize, r.n(2000) as usize + 1); for x in b[at..].iter_mut().take(l) { *x = 0 } }
        }
    }
}
fn all_rows(engine: &str, p: &Path) -> Result<Vec<String>, String> {
    let mut d = Db::open(engine, p)?;
    let mut v = vec![];
    for q in ["SELECT count(*), total(id), total(v), total(length(pad)) FROM t NOT INDEXED", "SELECT n, cnt, CAST(sum AS INT), CAST(len AS INT) FROM state"] { v.extend(d.rows(q)?.into_iter().map(|s| { let s = s.replace("Integer(", "Int(").replace('|', ", "); s.trim_matches(['[', ']']).to_string() })) }
    Ok(v)
}
fn journals(rounds: u64, seed: u64) -> bool {
    let dir = std::env::temp_dir().join(format!("torture{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut same, mut both, mut differ) = (0, 0, 0);
    for round in std::env::var("ROUND").ok().and_then(|r| r.parse().ok()).map_or(0..rounds, |r: u64| r..r + 1) {
        let mut r = Rng::new(seed * 1000 + round);
        let wal = r.n(2) == 0;
        let (a, x, y) = (dir.join("a.db"), dir.join("x.db"), dir.join("y.db"));
        make(&a, &mut r, wal);
        {
            let c = Connection::open(&a).unwrap();
            if !wal { c.execute_batch("PRAGMA cache_size = 2; BEGIN; UPDATE t SET v = v + 1; DELETE FROM t WHERE id % 3 = 0; INSERT INTO t (v, pad) SELECT v, pad FROM t LIMIT 300").unwrap() } else { for _ in 0..1 + r.n(5) { c.execute_batch("UPDATE t SET v = v + 1 WHERE id % 5 = 0; DELETE FROM t WHERE id % 7 = 0; UPDATE state SET n = n + 1").unwrap() } }
            copy(&a, &x);
        }
        let side = beside(&x, if wal { "-wal" } else { "-journal" });
        if let Ok(mut b) = std::fs::read(&side) { spoil(&mut b, &mut r); std::fs::write(&side, b).unwrap() }
        copy(&x, &y);
        let keep = dir.join("keep.db");
        copy(&x, &keep);
        let (p, q) = (all_rows("SQLite", &x), all_rows("slopsql", &y));
        match (&p, &q) { (Ok(a), Ok(b)) if a == b => same += 1, (Err(_), Err(_)) => both += 1,
            // what they make of the same bytes is another matter
            _ if std::fs::read(&x).unwrap() == std::fs::read(&y).unwrap() => same += 1,
            _ => { differ += 1; if differ < 6 { println!("round {round} ({}): SQLite {p:?}\n   slopsql {q:?}", if wal { "WAL" } else { "journal" }); copy(&keep, &std::env::temp_dir().join(format!("bad-journal-{round}.db"))) } } }
    }
    println!("{rounds} damaged journals and WALs: {same} recovered the same, {both} refused by both, {differ} otherwise");
    let _ = std::fs::remove_dir_all(&dir);
    differ == 0
}
/// The first statement that leaves a sound file unsound.
fn culprit(a: &Path, log: &[&str]) -> Option<String> {
    let x = beside(a, "-again");
    for n in 1..=log.len() {
        copy(a, &x);
        { let mut c = Conn::open(&x).ok()?; for q in &log[..n] { let _ = c.execute(q); } if c.in_transaction() { let _ = c.execute("COMMIT"); } }
        let m: String = Connection::open(&x).and_then(|c| c.query_row("PRAGMA integrity_check", [], |r| r.get(0))).unwrap_or_else(|e| e.to_string());
        if m != "ok" { return Some(format!("{:?}: {m}", &log[..n])) }
    }
    None
}
fn files(rounds: u64, seed: u64) -> bool {
    let dir = std::env::temp_dir().join(format!("torture{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::panic::set_hook(Box::new(|i| if std::env::var("BT").is_ok() { eprintln!("{i}\n{}", std::backtrace::Backtrace::force_capture()) }));
    let (mut n, mut told, mut crash, mut slow, mut wrong) = (0, 0, 0, 0, 0);
    for round in std::env::var("ROUND").ok().and_then(|r| r.parse().ok()).map_or(0..rounds, |r: u64| r..r + 1) {
        let mut r = Rng::new(seed * 1000 + round);
        let (a, x) = (dir.join("a.db"), dir.join("x.db"));
        make(&a, &mut r, false);
        { let c = Connection::open(&a).unwrap(); c.execute_batch("CREATE TABLE w (a, b, PRIMARY KEY (b, a)) WITHOUT ROWID; INSERT INTO w SELECT v, pad FROM t WHERE true ON CONFLICT DO NOTHING; CREATE TABLE g (x, y AS (x + 1) STORED); INSERT INTO g SELECT v FROM t; CREATE VIEW vv AS SELECT * FROM t; CREATE TRIGGER tr AFTER DELETE ON t BEGIN INSERT INTO g VALUES (old.v); END; CREATE UNIQUE INDEX ge ON g (x, abs(y), rowid) WHERE x > 5").or_else(|_| c.execute_batch("CREATE INDEX ge ON g (x, abs(y)) WHERE x > 5")).unwrap(); }
        let mut b = std::fs::read(&a).unwrap();
        let head = b[..100].to_vec();
        spoil(&mut b, &mut r);
        std::fs::write(&a, &b).unwrap();
        copy(&a, &x);
        // integrity_check says nothing of a header that is wrong about the kind of file
        let sound = b.len() >= 100 && b[..100] == head && check("SQLite", &a).is_ok();
        let list = ["SELECT * FROM t", "SELECT v, count(*) FROM t GROUP BY v", "SELECT * FROM t ORDER BY pad", "SELECT * FROM t WHERE v = 77", "SELECT * FROM t a JOIN w b ON a.v = b.a LIMIT 1000", "SELECT * FROM g WHERE x > 5 AND y > 3", "SELECT * FROM sqlite_master", "PRAGMA integrity_check", "PRAGMA quick_check", "INSERT INTO t SELECT id + 5000, v, pad || 'x' FROM t WHERE id < 90", "UPDATE t SET v = v * 2 + 1, pad = pad || 'abc' WHERE id % 3 = 0", "DELETE FROM t WHERE id % 4 = 1", "UPDATE w SET a = a + 1", "DELETE FROM w WHERE a % 2", "INSERT INTO g VALUES (5), (6), (zeroblob(20000))", "DROP TABLE g", "CREATE INDEX nx ON t (v, pad)", "REINDEX", "ANALYZE", "VACUUM", "DROP INDEX tv", "DELETE FROM t", "ALTER TABLE t ADD COLUMN q DEFAULT 5", "ALTER TABLE t DROP COLUMN pad", "BEGIN", "COMMIT", "ROLLBACK", "PRAGMA foreign_key_check", "CREATE TABLE z AS SELECT * FROM t"];
        let mut log: Vec<&str> = vec![];
        let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut c = match Conn::open(&x) { Ok(c) => c, Err(_) => return (1, false) };
            let stop = c.interrupter();
            let (tx, rx) = std::sync::mpsc::channel::<()>();
            let t = std::thread::spawn(move || if rx.recv_timeout(Duration::from_secs(20)) == Err(std::sync::mpsc::RecvTimeoutError::Timeout) { loop { stop.store(true, std::sync::atomic::Ordering::Relaxed); if rx.recv_timeout(Duration::from_millis(50)) != Err(std::sync::mpsc::RecvTimeoutError::Timeout) { break } } });
            let (mut told, begin) = (0, std::time::Instant::now());
            for _ in 0..25 { let q = list[r.n(list.len() as u64) as usize]; log.push(q); if c.execute(q).is_err() { told += 1 } }
            let _ = tx.send(());
            let _ = t.join();
            (told, begin.elapsed() > Duration::from_secs(20))
        }));
        n += 1;
        match got {
            Ok((e, s)) => { told += (e > 0) as u32; if s { slow += 1; if slow < 4 { println!("round {round}: over 20 s"); std::fs::write(std::env::temp_dir().join(format!("slow-{round}.db")), &b).unwrap() } }
                // a file with nothing wrong in it must stay that way
                else if sound { if let Err(m) = Connection::open(&x).and_then(|c| c.query_row("PRAGMA integrity_check", [], |r| r.get::<_, String>(0))).map_err(|e| e.to_string()).and_then(|s| if s == "ok" { Ok(()) } else { Err(s) }) { let was: String = Connection::open(&a).and_then(|c| c.query_row("PRAGMA integrity_check", [], |r| r.get(0))).unwrap_or_else(|e| e.to_string()); if was == "ok" { wrong += 1; if wrong < 4 { println!("round {round}: a sound file is now: {m}\n   {log:?}\n   {:?}", culprit(&a, &log)); std::fs::write(std::env::temp_dir().join(format!("wrong-{round}.db")), &b).unwrap() } } } } }
            Err(e) => { crash += 1; if crash < 6 { println!("round {round}: {}\n   {log:?}", e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()); std::fs::write(std::env::temp_dir().join(format!("crash-{round}.db")), &b).unwrap() } }
        }
    }
    println!("SQL on {n} damaged files: {told} reported, {crash} crashes, {slow} hangs, {wrong} sound files spoilt");
    let _ = std::fs::remove_dir_all(&dir);
    crash + slow + wrong == 0
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let num = |i: usize, d: u64| a.get(i).and_then(|x| x.parse().ok()).unwrap_or(d);
    if a.get(1).is_some_and(|x| x == "child") { return child(&a[2], Path::new(&a[3]), num(4, 1), num(5, 10)) }
    if a.get(1).is_some_and(|x| x == "check") { for e in ["SQLite", "slopsql"] { let t = std::env::temp_dir().join("check.db"); copy(Path::new(&a[2]), &t); println!("{e}: {:?}", check(e, &t)) } return }
    let ok = match a.get(1).map_or("", |s| &s[..]) { "power" => power(num(2, 50), num(3, 1)), "faults" => faults(num(2, 300), num(3, 1)), "journals" => journals(num(2, 500), num(3, 1)), "files" => files(num(2, 300), num(3, 1)), _ => { eprintln!("torture power|faults|journals|files [rounds] [seed]"); false } };
    if !ok { std::process::exit(1) }
}
