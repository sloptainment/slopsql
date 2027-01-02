//! Statements that differ only in their values share a plan in slopsql. This runs many of each
//! shape, with awkward values, and wants what SQLite gives for every one.
//! `shapes ROUNDS SEED`
use rusqlite::types::ValueRef;
use slopsql::{lite::Conn, sqlite::Cell};
struct Rng(u64);
impl Rng {
    fn n(&mut self, n: usize) -> usize { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as usize % n }
    fn of<'a, T: ?Sized>(&mut self, v: &[&'a T]) -> &'a T { v[self.n(v.len())] }
}
fn value(r: &mut Rng) -> String {
    match r.n(12) {
        0 => r.of(&["9223372036854775807", "9223372036854775808", "999999999999999999", "-9223372036854775808", "1e3", "0x10", "1_000", "00012", "5.", ".5", "1.0", "-0.0", "2.5e-3", "123456789012345678"]).into(),
        1 => r.of(&["NULL", "x'31'", "x''", "TRUE", "current_date > 'a'", "+5", "- 5", "(5)", "5 + 1", "- -5"]).into(),
        2 | 3 => r.of(&["''", "'it''s'", "'5'", "'05'", "' 5'", "'5.0'", "'a'", "'A'", "'a '", "'-- no'", "'/* no */'", "'?'", "';'", "'é'", "'1e1'", "\"b\"", "'x''x'"]).into(),
        4 => format!("{}.{}", r.n(20), r.of(&["0", "5", "25"])),
        5 => format!("-{}", r.n(20)),
        6 => format!("'{}'", r.n(20)),
        _ => format!("{}", r.n(20)),
    }
}
/// `$`: a value; `@`: a column.
const SHAPES: &[&str] = &[
    "SELECT * FROM t WHERE id = $", "SELECT a, b, 5 FROM t WHERE a = $", "SELECT id, a + 1, 'k' FROM t WHERE @ = $ AND @ = $", "SELECT * FROM t WHERE $ = @", "SELECT * FROM t WHERE @ > $ AND b = $",
    "SELECT id FROM t WHERE a = $ AND b BETWEEN $ AND $", "SELECT * FROM t WHERE a = $ ORDER BY 1 LIMIT 2", "SELECT count(*), sum(c), 1 + 2 FROM t WHERE a = $", "SELECT id, typeof(@) FROM t WHERE @ = $;", "SELECT * FROM t WHERE c = $ OR a = $",
    "SELECT * FROM t x JOIN u ON u.k = x.b WHERE x.id = $ AND u.v <> $", "SELECT id, $ FROM t WHERE id = $", "SELECT $ FROM t WHERE b = $", "SELECT * FROM t WHERE id IN ($, $)", "SELECT @, count(*), max(id) FROM t WHERE a = $ GROUP BY 1 ORDER BY max(id)", "select * from u where k=$", "SELECT * FROM u WHERE k = $ AND v = $",
    "INSERT INTO t (a, b, c, d) VALUES ($, $, $, $)", "INSERT INTO t VALUES ($, $, $, $, $)", "INSERT OR REPLACE INTO t VALUES ($, $, $, $, $)", "INSERT OR IGNORE INTO u VALUES ($, $)", "INSERT INTO u VALUES ($, $) ON CONFLICT (k) DO UPDATE SET v = v || $", "INSERT INTO t (a, b) VALUES ($, $) RETURNING id, a, $", "INSERT INTO t (a, b) VALUES ($, $), ($, $)",
    "UPDATE t SET @ = $ WHERE id = $", "UPDATE t SET a = a + $, b = $ WHERE id = $", "UPDATE t SET c = c || $ WHERE a = $", "UPDATE OR IGNORE u SET k = $ WHERE k = $", "UPDATE t SET d = $ * d - $ WHERE b = $ AND @ < $", "UPDATE t SET id = $ WHERE id = $", "UPDATE t SET a = CASE WHEN a > $ THEN $ ELSE a END WHERE id = $",
    "DELETE FROM t WHERE id = $", "DELETE FROM t WHERE a = $ AND @ = $", "DELETE FROM u WHERE k = $",
];
fn show(c: &Cell) -> String { match c { Cell::Null => "NULL".into(), Cell::Int(i) => i.to_string(), Cell::Real(f) => format!("{f:?}r"), Cell::Text(t) => format!("'{}'", String::from_utf8_lossy(t)), Cell::Blob(b) => format!("{b:?}") } }
type Answer = Result<Vec<String>, String>;
fn ours(c: &mut Conn, s: &str) -> Answer { c.query(s, &[]).map(|o| o.rows.iter().map(|r| r.iter().map(show).collect::<Vec<_>>().join("|")).collect()).map_err(|e| e.message.clone()) }
fn theirs(c: &rusqlite::Connection, s: &str) -> Answer {
    let e = |e: rusqlite::Error| match e { rusqlite::Error::SqliteFailure(_, Some(m)) => m, rusqlite::Error::SqlInputError { msg, .. } => msg, e => e.to_string() };
    let mut q = c.prepare(s).map_err(e)?;
    let n = q.column_count();
    let mut rows = q.raw_query();
    let mut out = vec![];
    while let Some(r) = rows.next().map_err(e)? {
        out.push((0..n).map(|i| show(&match r.get_ref(i).unwrap() { ValueRef::Null => Cell::Null, ValueRef::Integer(i) => Cell::Int(i), ValueRef::Real(f) => Cell::Real(f), ValueRef::Text(t) => Cell::Text(t.into()), ValueRef::Blob(b) => Cell::Blob(b.into()) })).collect::<Vec<_>>().join("|"));
    }
    Ok(out)
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (rounds, seed) = (a.get(1).map_or(200, |x| x.parse().unwrap()), a.get(2).map_or(1, |x| x.parse::<u64>().unwrap()));
    let (mut n, mut bad, mut failed) = (0, 0, 0);
    for round in 0..rounds {
        let mut r = Rng((seed * 1_000_003 + round).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        for _ in 0..5 { r.n(2); }
        let (mut e, c) = (Conn::memory(), rusqlite::Connection::open_in_memory().unwrap());
        let ty = |r: &mut Rng| r.of(&["INTEGER", "TEXT", "REAL", "NUMERIC", "", "BLOB", "INT NOT NULL", "TEXT COLLATE NOCASE", "INT CHECK (@ <> 7)", "TEXT DEFAULT 'z'"]).to_string();
        let mut setup = vec![format!("CREATE TABLE t (id INTEGER PRIMARY KEY, {})", ["a", "b", "c", "d"].map(|c| format!("{c} {}", ty(&mut r).replace('@', c))).join(", ")), format!("CREATE TABLE u (k {} PRIMARY KEY, v){}", r.of(&["INTEGER", "TEXT", "INT", "TEXT COLLATE NOCASE"]), r.of(&["", " WITHOUT ROWID"]))];
        for (i, x) in ["a", "b, c", "a, b", "c DESC", "a + 1", "d COLLATE NOCASE", "b", "abs(b)", "json_extract(c, '$.a')"].iter().enumerate() { if r.n(3) == 0 { setup.push(format!("CREATE INDEX i{i} ON t ({x})")) } }
        if r.n(6) == 0 { setup.push("CREATE INDEX part ON t (b) WHERE a = 5".into()) }
        if r.n(5) == 0 { setup.push("CREATE TRIGGER tr AFTER INSERT ON t BEGIN INSERT OR IGNORE INTO u VALUES (new.a, 5); END".into()) }
        for s in &setup { assert_eq!(ours(&mut e, s), theirs(&c, s), "{s}") }
        let shapes: Vec<String> = (0..8).map(|_| { let mut s = r.of(SHAPES).to_string(); while s.contains('@') { s = s.replacen('@', r.of(&["a", "b", "c", "d", "id", "+a", "t.b"]), 1) } s }).chain(["INSERT INTO t VALUES ($, $, $, $, $)".into(), "INSERT INTO u VALUES ($, $)".into()]).collect();
        let mut log = vec![];
        for step in 0..150 {
            let mut s = if step < 30 { shapes[8 + step % 2].clone() } else { shapes[r.n(10)].clone() };
            while s.contains('$') { s = s.replacen('$', &value(&mut r), 1) }
            if r.n(40) == 0 { s = r.of(&["CREATE INDEX IF NOT EXISTS late ON t (c)", "DROP INDEX IF EXISTS late", "ALTER TABLE t ADD COLUMN z DEFAULT 5", "BEGIN", "COMMIT", "ROLLBACK", "DROP INDEX IF EXISTS i0", "BEGIN", "BEGIN", "SAVEPOINT s", "ROLLBACK TO s", "RELEASE s"]).into() }
            log.push(s.clone());
            n += 1;
            let (mut x, mut y) = (ours(&mut e, &s), theirs(&c, &s));
            failed += y.is_err() as usize;
            let (p, q) = (x.clone(), y.clone());
            if !s.contains("ORDER") { for v in [&mut x, &mut y].into_iter().flatten() { v.sort() } }
            // SQLite picks ids at random from here on
            if ["t", "u"].iter().any(|t| theirs(&c, &format!("SELECT 1 FROM {t} WHERE rowid = 9223372036854775807")).is_ok_and(|r| !r.is_empty())) { break }
            let same = match (&x, &y) { (Ok(x), Ok(y)) => x == y, (Err(x), Err(y)) => x == y || !x.contains("constraint"), _ => false };
            let after = ["SELECT changes(), total_changes(), last_insert_rowid()", "SELECT * FROM t ORDER BY id", "SELECT * FROM u ORDER BY k, v"].iter().find_map(|q| { let (a, b) = (ours(&mut e, q), theirs(&c, q)); (a != b).then(|| format!("{q}\n  slopsql {a:?}\n  SQLite  {b:?}")) });
            if !same || after.is_some() {
                bad += 1;
                println!("-- round {round}\n{};\n{};\n  slopsql {p:?}\n  SQLite  {q:?}\n{}", setup.join(";\n"), log.iter().rev().take(4).rev().cloned().collect::<Vec<_>>().join(";\n"), after.unwrap_or_default());
                break;
            }
        }
    }
    println!("{rounds} databases, {n} statements ({failed} refused by SQLite): {bad} databases with a difference");
    if bad > 0 { std::process::exit(1) }
}
