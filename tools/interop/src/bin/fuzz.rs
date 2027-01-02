//! Broken and odd SQL: statements from `sql/` and some of its own, with words taken out, added,
//! doubled and swapped. slopsql must not crash, and should take what SQLite takes, with the same answer.
//! `fuzz ROUNDS SEED [show]`
use rusqlite::types::ValueRef;
use slopsql::{lite::Conn, sqlite::Cell};
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};
struct Rng(u64);
impl Rng {
    fn n(&mut self, n: usize) -> usize { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as usize % n.max(1) }
    fn of<'a, T>(&mut self, v: &'a [T]) -> &'a T { &v[self.n(v.len())] }
}
const SETUP: &str = "CREATE TABLE t (id INTEGER PRIMARY KEY, a INT, b TEXT COLLATE NOCASE, c, d REAL DEFAULT 1.5);
CREATE TABLE u (k TEXT PRIMARY KEY, v, w AS (v || 'w') STORED) WITHOUT ROWID;
CREATE TABLE p (x INTEGER PRIMARY KEY AUTOINCREMENT, y REFERENCES t ON DELETE CASCADE, z NOT NULL DEFAULT 'z' CHECK (z <> 'bad'));
CREATE INDEX ta ON t (a, b); CREATE UNIQUE INDEX tc ON t (c DESC) WHERE c > 5; CREATE INDEX te ON t (a + 1);
CREATE VIEW v1 AS SELECT a, count(*) AS n FROM t GROUP BY a;
CREATE TRIGGER g AFTER INSERT ON t WHEN new.a > 3 BEGIN INSERT INTO u (k, v) VALUES (new.id, new.b) ON CONFLICT DO NOTHING; END;
CREATE TRIGGER h INSTEAD OF DELETE ON v1 BEGIN DELETE FROM t WHERE a = old.a; END;
INSERT INTO t VALUES (1, 1, 'one', 10, 0.5), (2, 2, 'Two', NULL, 2), (3, 3, 'THREE', x'0102', -1e10), (4, 4, '4', '4', NULL), (5, 5, '', 5.5, 0), (9, -9, 'nine', 1e300, 9);
INSERT INTO u VALUES ('a', 1), ('B', 2.5), ('c', NULL); INSERT INTO p (y) VALUES (1), (2), (NULL);";
const SEEDS: &[&str] = &[
    "SELECT * FROM t WHERE a = 3", "SELECT a, b FROM t ORDER BY c DESC, id LIMIT 3 OFFSET 1", "SELECT t.a, u.v FROM t LEFT JOIN u ON u.k = t.b WHERE t.id > 1", "SELECT count(*), sum(a), group_concat(b, '-') FROM t GROUP BY a > 2 HAVING count(*) > 1",
    "SELECT id, sum(a) OVER (PARTITION BY a > 2 ORDER BY id ROWS BETWEEN 1 PRECEDING AND CURRENT ROW) FROM t", "WITH RECURSIVE g(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM g WHERE n < 10) SELECT n FROM g", "SELECT (SELECT max(a) FROM t AS y WHERE y.id < x.id) FROM t AS x",
    "SELECT * FROM t WHERE EXISTS (SELECT 1 FROM p WHERE p.y = t.id) UNION SELECT * FROM t WHERE a IN (1, 2, 3) ORDER BY 1", "INSERT INTO t (a, b) VALUES (7, 'x'), (8, 'y') RETURNING id, a + 1", "INSERT INTO u VALUES ('a', 9) ON CONFLICT (k) DO UPDATE SET v = excluded.v + u.v WHERE u.v < 5",
    "UPDATE t SET a = a + 1, b = upper(b) WHERE id BETWEEN 2 AND 4", "UPDATE t SET d = u.v FROM u WHERE u.k = t.b", "DELETE FROM t WHERE id = 3 OR b LIKE 'n%'", "DELETE FROM v1 WHERE a = 1", "INSERT OR REPLACE INTO t SELECT id + 1, a, b, c, d FROM t WHERE id < 3",
    "SELECT json_extract('{\"a\":[1,2,{\"b\":3}]}', '$.a[2].b'), json_array(1, 'x', NULL), '[1,2]' ->> 1", "SELECT date('2024-02-29', '+1 year'), strftime('%Y-%j', 0, 'unixepoch')", "SELECT printf('%05.2f|%-5s|%x', 3.14159, 'ab', 255), substr('hello', -3, 2), replace('aXbX', 'X', 'yy')",
    "CREATE TABLE IF NOT EXISTS n1 (a INTEGER PRIMARY KEY, b TEXT UNIQUE, CHECK (b <> ''), FOREIGN KEY (a) REFERENCES t (id))", "CREATE INDEX IF NOT EXISTS n2 ON t (b COLLATE BINARY DESC) WHERE a IS NOT NULL", "ALTER TABLE t ADD COLUMN e DEFAULT 5", "ALTER TABLE t RENAME COLUMN c TO cc", "ALTER TABLE p RENAME TO pp", "DROP INDEX IF EXISTS ta",
    "CREATE TRIGGER IF NOT EXISTS n3 BEFORE UPDATE OF a ON t FOR EACH ROW BEGIN SELECT CASE WHEN new.a < 0 THEN raise(ABORT, 'no') END; END", "CREATE TEMP VIEW n4 AS SELECT * FROM t NATURAL JOIN p", "SAVEPOINT s", "RELEASE s", "ROLLBACK TO s", "BEGIN IMMEDIATE", "COMMIT", "EXPLAIN QUERY PLAN SELECT 1", "PRAGMA table_info(t)", "PRAGMA foreign_keys = ON", "REINDEX t", "VACUUM", "ANALYZE",
    "SELECT CASE a WHEN 1 THEN 'x' ELSE cast(b AS INTEGER) END, a IS NOT DISTINCT FROM 2, NOT a, -a, ~a, a << 2, a % 2, a || b FROM t", "VALUES (1, 2), (3, 4) EXCEPT VALUES (1, 2)", "SELECT * FROM t AS x JOIN t AS y USING (id) RIGHT JOIN p ON p.y = x.id", "SELECT * FROM json_each('[1,2,3]') WHERE value > 1",
];
const WORDS: &[&str] = &["SELECT", "FROM", "WHERE", "AND", "OR", "NOT", "NULL", "IN", "IS", "LIKE", "GLOB", "BETWEEN", "CASE", "WHEN", "THEN", "ELSE", "END", "ORDER BY", "GROUP BY", "HAVING", "LIMIT", "OFFSET", "JOIN", "LEFT", "FULL", "CROSS", "NATURAL", "ON", "USING", "UNION", "ALL", "EXCEPT", "INTERSECT", "VALUES", "DISTINCT", "AS", "DESC", "ASC", "NULLS FIRST", "COLLATE NOCASE", "CAST(a AS TEXT)", "EXISTS", "WITH", "RECURSIVE", "OVER ()", "FILTER (WHERE a)", "PARTITION BY", "ROWS", "RANGE", "GROUPS", "UNBOUNDED", "PRECEDING", "FOLLOWING", "EXCLUDE TIES", "RETURNING *", "DEFAULT", "INDEXED BY ta", "NOT INDEXED", "REPLACE", "IGNORE", "ABORT", "FAIL", "ROLLBACK", "STRICT", "WITHOUT ROWID", "GENERATED ALWAYS AS", "PRIMARY KEY", "UNIQUE", "CHECK", "REFERENCES t", "TEMP", "ISNULL", "NOTNULL", "ESCAPE", "MATCH", "REGEXP", "RAISE(IGNORE)", "INSERT", "UPDATE", "DELETE", "SET", "INTO",
    "(", ")", ",", ".", ";", "*", "+", "-", "/", "%", "||", "=", "==", "<>", "<", ">=", "<<", "&", "|", "~", "->", "->>", "?", ":x", "@", "$", "#",
    "a", "b", "c", "id", "rowid", "t", "u", "p", "v1", "x", "k", "v", "n", "new", "old", "excluded", "main", "temp", "sqlite_master", "\"a\"", "[b]", "`c`", "\"no such\"", "t.a", "main.t", "main.t.a",
    "0", "1", "-1", "2", "5", "9223372036854775807", "9223372036854775808", "-9223372036854775808", "1e308", "1e999", "0.1", ".5", "0x7f", "0xffffffffffffffff", "1_000", "''", "'a'", "'1'", "' 2 '", "'it''s'", "x''", "x'ff'", "x'0'", "'", "\"", "--", "/*", "*/", "é", "\u{0}", "TRUE", "FALSE", "CURRENT_TIMESTAMP",
    "abs(a)", "count(*)", "max(a, 1)", "min(a)", "sum(a)", "avg(d)", "length(b)", "coalesce(a, b)", "typeof(c)", "hex(c)", "quote(c)", "round(d, 1)", "instr(b, 'e')", "char(65, 0, 1114111)", "unicode(b)", "zeroblob(3)", "substr(c, 2)", "trim(b, 'e')", "ifnull(a, 0)", "nullif(a, 1)", "iif(a, 1, 2)", "printf('%d', a)", "printf('%s%n', a)", "format('%.*f', 3, d)", "json(b)", "json_object('a', a)", "json_group_array(a)", "json_each('[1]')", "row_number()", "lag(a)", "ntile(2)", "nth_value(a, 2)", "date(a)", "julianday('now')", "datetime(d, 'weekday 1')", "total_changes()", "last_insert_rowid()", "likelihood(a, 0.5)", "sqlite_version() > 'a'", "median(a)", "unhex('4z', 'z')", "concat(a, b)", "octet_length(b)", "pow(a, 2)", "sign(a)",
];
fn words(s: &str) -> Vec<String> {
    let c: Vec<char> = s.chars().collect();
    let (mut i, mut v) = (0, vec![]);
    while i < c.len() {
        let a = i;
        if c[i].is_whitespace() { while i < c.len() && c[i].is_whitespace() { i += 1 } continue }
        if c[i] == '\'' || c[i] == '"' { i += 1; while i < c.len() && c[i] != c[a] { i += 1 } i = (i + 1).min(c.len()) }
        else if c[i].is_alphanumeric() || c[i] == '_' { while i < c.len() && (c[i].is_alphanumeric() || c[i] == '_' || c[i] == '.') { i += 1 } }
        else { i += 1; if i < c.len() && ["<>", "<=", ">=", "||", "->", "<<", ">>", "=="].contains(&&c[a..=i].iter().collect::<String>()[..]) { i += 1 } }
        v.push(c[a..i].iter().collect());
    }
    v
}
const NAMES: &[&str] = &["a", "b", "c", "d", "id", "rowid", "k", "v", "w", "x", "y", "z", "n", "t.a", "t.id", "u.k"];
const TABLES: &[&str] = &["t", "u", "p", "v1", "n1", "main.t", "(SELECT 1 AS a, 2 AS id)", "sqlite_master", "json_each('[1,2]')"];
const VALUES: &[&str] = &["0", "1", "-1", "2", "5", "9", "9223372036854775807", "-9223372036854775808", "1e300", "0.1", "2.5", "NULL", "''", "'a'", "'B'", "'1'", "' 2 '", "'it''s'", "x''", "x'ff'", "'4'", "'n%'", "TRUE"];
const OPS: &[&str] = &["=", "<>", "<", "<=", ">", ">=", "+", "-", "*", "/", "%", "||", "&", "|", "<<", ">>", "AND", "OR", "IS", "IS NOT", "LIKE", "GLOB", "->", "->>", "IS DISTINCT FROM", ","];
/// Puts something of the same kind in the place of a word.
fn swap(r: &mut Rng, w: &str) -> String {
    let c = w.chars().next().unwrap_or(' ');
    let low = w.to_lowercase();
    let call = WORDS.iter().filter(|w| w.contains('(') && w.len() > 2).collect::<Vec<_>>();
    if c.is_ascii_digit() || c == '\'' || low == "null" { return match r.n(8) { 0 => r.of(NAMES).to_string(), 1 => r.of(&call).to_string(), _ => r.of(VALUES).to_string() } }
    if ["t", "u", "p", "v1"].contains(&&low[..]) { return r.of(TABLES).to_string() }
    if OPS.iter().any(|o| o.eq_ignore_ascii_case(w)) { return r.of(OPS).to_string() }
    if NAMES.contains(&&low[..]) { return match r.n(6) { 0 => r.of(VALUES).to_string(), 1 => r.of(&call).to_string(), _ => r.of(NAMES).to_string() } }
    for set in [&["LEFT", "RIGHT", "FULL", "CROSS", "INNER", "NATURAL"][..], &["UNION", "EXCEPT", "INTERSECT", "UNION ALL"], &["ASC", "DESC"], &["ROWS", "RANGE", "GROUPS"], &["PRECEDING", "FOLLOWING"], &["ABORT", "FAIL", "IGNORE", "REPLACE", "ROLLBACK"], &["count", "sum", "avg", "min", "max", "total", "group_concat", "json_group_array"], &["WHERE", "ON", "HAVING"], &["BEFORE", "AFTER", "INSTEAD OF"], &["INSERT", "UPDATE", "DELETE"], &["INTEGER", "INT", "TEXT", "REAL", "BLOB", "NUMERIC", "ANY"], &["UNIQUE", "NOT NULL", "PRIMARY KEY"]] { if set.iter().any(|x| x.eq_ignore_ascii_case(w)) { return r.of(set).to_string() } }
    r.of(WORDS).to_string()
}
fn spoil(r: &mut Rng, all: &[Vec<String>]) -> String {
    let mut v = r.of(all).clone();
    let wild = r.n(4) == 0;
    for _ in 0..r.n(4) {
        let i = r.n(v.len() + 1);
        match if wild { r.n(10) } else { 9 + r.n(3) } {
            0 if i < v.len() => { v.remove(i); }
            1 if i < v.len() => { let w = v[i].clone(); v.insert(i, w) }
            2 if i < v.len() => { let j = r.n(v.len()); v.swap(i, j) }
            3 if i < v.len() => v[i] = r.of(WORDS).to_string(),
            4 => { let o = r.of(all); let a = r.n(o.len()); let b = a + r.n(8).min(o.len() - a); v.splice(i..i, o[a..b].to_vec()); }
            5 => { let o = r.of(all); let a = r.n(o.len()); v.truncate(i); v.extend_from_slice(&o[a..]) }
            6 if i < v.len() && v[i].len() > 1 => { let k = v[i].chars().count(); let j = r.n(k); v[i] = v[i].chars().enumerate().filter(|x| x.0 != j).map(|x| x.1).collect() }
            7 => { let n = 1 + r.n(30); let w = r.of(WORDS).to_string(); for _ in 0..n { v.insert(i, w.clone()) } }
            8 => v.insert(i, r.of(WORDS).to_string()),
            // one value more: `x` becomes `x + y`, or goes into a function
            10 if i < v.len() && (v[i].starts_with(|c: char| c.is_ascii_digit() || c == '\'') || NAMES.contains(&&v[i][..])) => { let (a, o, b) = (v[i].clone(), r.of(OPS).to_string(), swap(r, "1")); v[i] = match r.n(5) { 0 => format!("({a} {o} {b})"), 1 => format!("abs({a})"), 2 => format!("coalesce({a}, {b})"), 3 => format!("(SELECT {a})"), _ => format!("CASE WHEN {a} THEN {b} ELSE {a} END") } }
            _ => if i < v.len() { v[i] = swap(r, &v[i].clone()) },
        }
        v.truncate(200);
        if v.is_empty() { v.push(";".into()) }
    }
    v.join(" ")
}
fn show(c: &Cell) -> String { match c { Cell::Null => "NULL".into(), Cell::Int(i) => i.to_string(), Cell::Real(f) => format!("{f:?}r"), Cell::Text(t) => format!("'{}'", String::from_utf8_lossy(t)), Cell::Blob(b) => format!("{b:?}") } }
type Answer = Result<Vec<String>, String>;
fn theirs(c: &rusqlite::Connection, s: &str) -> Answer {
    let e = |e: rusqlite::Error| match e { rusqlite::Error::SqliteFailure(_, Some(m)) => m, rusqlite::Error::SqlInputError { msg, .. } => msg, e => e.to_string() };
    // the first statement only, as slopsql does
    let mut q = c.prepare(s).map_err(e)?;
    let n = q.column_count();
    let mut rows = q.raw_query();
    let mut out = vec![];
    while let Some(r) = rows.next().map_err(e)? { out.push((0..n).map(|i| show(&match r.get_ref(i).unwrap() { ValueRef::Null => Cell::Null, ValueRef::Integer(i) => Cell::Int(i), ValueRef::Real(f) => Cell::Real(f), ValueRef::Text(t) => Cell::Text(t.into()), ValueRef::Blob(b) => Cell::Blob(b.into()) })).collect::<Vec<_>>().join("|")); }
    Ok(out)
}
fn run() {
    let a: Vec<String> = std::env::args().collect();
    let (rounds, seed) = (a.get(1).map_or(1000, |x| x.parse().unwrap()), a.get(2).map_or(1, |x| x.parse::<u64>().unwrap()));
    let mut all: Vec<Vec<String>> = SEEDS.iter().map(|s| words(s)).collect();
    if let Ok(d) = std::fs::read_dir("sql") { for f in d.flatten() { if let Ok(s) = std::fs::read_to_string(f.path()) { all.extend(s.split(";\n").filter(|s| s.len() < 400 && !["ATTACH", "PRAGMA", "BEGIN"].iter().any(|w| s.to_uppercase().contains(w))).flat_map(|s| s.split("; ")).map(words).filter(|w| !w.is_empty())) } } }
    all.sort();
    std::panic::set_hook(Box::new(|_| {}));
    let (mut n, mut ok, mut crash, mut judged, mut wrong, mut slow) = (0, 0, 0, 0, 0, 0);
    let mut why: std::collections::BTreeMap<String, (usize, String)> = Default::default();
    for round in 0..rounds {
        let mut r = Rng((seed * 1_000_003 + round).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        for _ in 0..5 { r.n(2); }
        let (mut e, c) = (Conn::memory(), rusqlite::Connection::open_in_memory().unwrap());
        e.execute(SETUP).unwrap_or_else(|e| panic!("{}", e.message));
        c.execute_batch(SETUP).unwrap();
        let keys = if r.n(2) == 0 { "PRAGMA foreign_keys = ON" } else { "PRAGMA foreign_keys = OFF" };
        let _ = (e.execute(keys), c.execute_batch(keys));
        let stop = e.interrupter();
        let clock = std::sync::Arc::new(std::sync::Mutex::new(None::<Instant>));
        let (k2, s2, h) = (clock.clone(), stop.clone(), c.get_interrupt_handle());
        let (tx, rx) = std::sync::mpsc::channel::<()>();
        let watch = std::thread::spawn(move || while rx.recv_timeout(Duration::from_millis(20)) == Err(std::sync::mpsc::RecvTimeoutError::Timeout) { if k2.lock().unwrap().is_some_and(|t| t.elapsed() > Duration::from_millis(300)) { s2.store(true, Ordering::Relaxed); h.interrupt() } });
        let mut log: Vec<String> = vec![];
        for _ in 0..40 {
            let s = spoil(&mut r, &all);
            let up = s.to_uppercase();
            if ["ATTACH", "VACUUM INTO", "RANDOM", "NOW", "CURRENT_", "EXPLAIN", "PRAGMA", "SQLITE_VERSION", "SQLITE_SOURCE", "LOAD_EXT", "RTREE", "FTS"].iter().any(|w| up.contains(w)) { if up.contains("ATTACH") { continue } }
            if s.contains('\0') && r.n(4) > 0 { continue }
            if s.find(';').is_some_and(|i| s[i..].trim_start_matches([';', ' ']).len() > 0) && !up.contains("TRIGGER") { continue }
            n += 1;
            *clock.lock().unwrap() = Some(Instant::now());
            let x = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match e.step(&s, 0, &[]).1 { None => Ok(vec![]), Some(Ok(o)) => Ok(o.rows.iter().map(|r| r.iter().map(show).collect::<Vec<_>>().join("|")).collect::<Vec<_>>()), Some(Err(e)) => Err(e.message.clone()) }));
            let t = clock.lock().unwrap().take().unwrap().elapsed();
            stop.store(false, Ordering::Relaxed);
            let Ok(x) = x else { crash += 1; println!("-- CRASH in round {round}\n{};\n{s};", log.join(";\n")); break };
            if t > Duration::from_secs(2) { slow += 1; println!("-- {t:?} in round {round}\n{s};") }
            *clock.lock().unwrap() = Some(Instant::now());
            let y = theirs(&c, &s);
            *clock.lock().unwrap() = None;
            ok += y.is_ok() as usize;
            log.push(s.clone());
            if x == Err("interrupted".into()) || y == Err("interrupted".into()) { break }
            let odd = ["RANDOM", "NOW", "CURRENT_", "EXPLAIN", "PRAGMA", "SQLITE_", "ANALYZE", "JULIANDAY", "DATE", "TIME"].iter().any(|w| up.contains(w));
            judged += 1;
            let (mut p, mut q) = (x.clone(), y.clone());
            if !up.contains("ORDER BY") { for v in [&mut p, &mut q].into_iter().flatten() { v.sort() } }
            let same = match (&p, &q) { (Ok(x), Ok(y)) => x == y || odd, (Err(_), Err(_)) => true, _ => false };
            // rusqlite's own ideas
            if matches!(&y, Err(m) if m == "Multiple statements provided" || m.starts_with("SQL is empty")) { break }
            if !same {
                wrong += 1;
                let m = match (&x, &y) { (Err(m), Ok(_)) => format!("only slopsql refuses: {m}"), (Ok(_), Err(m)) => format!("only SQLite refuses: {m}"), _ => "other rows".into() };
                let key: String = m.chars().take(60).collect::<String>().split('"').next().unwrap().into();
                let w = why.entry(key).or_insert((0, String::new()));
                w.0 += 1;
                if w.1.is_empty() || s.len() < w.1.len() { w.1 = format!("{s}\n      {}\n      {}", format!("{x:?}").chars().take(300).collect::<String>(), format!("{y:?}").chars().take(300).collect::<String>()) }
                break;
            }
            // the same state after it
            let after = ["SELECT * FROM t ORDER BY id", "SELECT * FROM u ORDER BY k", "SELECT * FROM p ORDER BY x", "SELECT type, name, tbl_name, sql FROM sqlite_master WHERE name NOT LIKE 'sqlite_stat%' ORDER BY name", if up.contains("VACUUM") { "SELECT changes()" } else { "SELECT changes(), last_insert_rowid()" }];
            if let Some(q) = after.iter().find(|q| { let (x, y) = (e.query(q, &[]).map(|o| o.rows.iter().map(|r| r.iter().map(show).collect::<Vec<_>>().join("|")).collect::<Vec<_>>()).map_err(|e| e.message.clone()), theirs(&c, q)); match (x, y) { (Ok(x), Ok(y)) => x != y, (Err(_), Err(_)) => false, _ => true } }) {
                let (x, y) = (e.query(q, &[]).map(|o| o.rows.iter().map(|r| r.iter().map(show).collect::<Vec<_>>().join("|")).collect::<Vec<_>>()).map_err(|e| e.message.clone()), theirs(&c, q));
                wrong += 1;
                let d = match (&x, &y) { (Ok(x), Ok(y)) => format!("{:?}\n      {:?}", x.iter().filter(|r| !y.contains(r)).take(3).collect::<Vec<_>>(), y.iter().filter(|r| !x.contains(r)).take(3).collect::<Vec<_>>()), _ => format!("{x:?}\n      {y:?}") };
                let w = why.entry(format!("afterwards: {q}")).or_insert((0, String::new()));
                w.0 += 1;
                if w.1.is_empty() || log.len() < 3 { w.1 = format!("{}\n   -> {s}\n      {}", log.iter().rev().skip(1).take(3).rev().cloned().collect::<Vec<_>>().join(" ;; ").chars().take(900).collect::<String>(), d.chars().take(700).collect::<String>()) }
                break;
            }
        }
        let _ = tx.send(());
        let _ = watch.join();
    }
    let mut w: Vec<_> = why.into_iter().collect();
    w.sort_by_key(|x| std::cmp::Reverse(x.1 .0));
    for (k, (n, s)) in w.iter().take(a.get(3).and_then(|x| x.parse().ok()).unwrap_or(0)) { println!("{n:5} {k}\n      {s}") }
    println!("{n} statements, {ok} of them fine for SQLite: {crash} crashes, {slow} that could not be stopped in time, {wrong} of {judged} judged otherwise");
    if crash > 0 { std::process::exit(1) }
}
fn main() { std::thread::Builder::new().stack_size(1 << 26).spawn(run).unwrap().join().unwrap() }
