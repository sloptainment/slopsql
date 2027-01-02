//! Statements that programs written for SQLite use and other databases mostly lack: does slopsql
//! run them and give the same answer? Each line has its setup before the last `;`.
use rusqlite::{types::ValueRef, Connection};
use slopsql::engine::{Engine, Outcome};
const LIST: &str = "
typeless columns|CREATE TABLE t (a, b); INSERT INTO t VALUES (1, 'x'); SELECT a, b FROM t
text in an INTEGER column|CREATE TABLE t (a INTEGER); INSERT INTO t VALUES ('abc'); SELECT a FROM t
64-bit INTEGER|CREATE TABLE t (a INTEGER); INSERT INTO t VALUES (3000000000); SELECT a FROM t
rowid|CREATE TABLE t (a TEXT); INSERT INTO t VALUES ('x'); SELECT rowid, a FROM t
INTEGER PRIMARY KEY fills itself|CREATE TABLE t (id INTEGER PRIMARY KEY, a TEXT); INSERT INTO t (a) VALUES ('x'); SELECT id, a FROM t
AUTOINCREMENT|CREATE TABLE t (id INTEGER PRIMARY KEY AUTOINCREMENT, a TEXT); INSERT INTO t (a) VALUES ('x'); SELECT id FROM t
last_insert_rowid()|CREATE TABLE t (id INTEGER PRIMARY KEY, a TEXT); INSERT INTO t VALUES (7, 'x'); SELECT last_insert_rowid()
INSERT OR REPLACE|CREATE TABLE t (id INTEGER PRIMARY KEY, a TEXT); INSERT INTO t VALUES (1, 'x'); INSERT OR REPLACE INTO t VALUES (1, 'y'); SELECT a FROM t
INSERT OR IGNORE|CREATE TABLE t (id INTEGER PRIMARY KEY, a TEXT); INSERT INTO t VALUES (1, 'x'); INSERT OR IGNORE INTO t VALUES (1, 'y'); SELECT a FROM t
ON CONFLICT DO UPDATE|CREATE TABLE t (id INTEGER PRIMARY KEY, a TEXT); INSERT INTO t VALUES (1, 'x'); INSERT INTO t VALUES (1, 'y') ON CONFLICT (id) DO UPDATE SET a = excluded.a; SELECT a FROM t
RETURNING|CREATE TABLE t (id INTEGER PRIMARY KEY, a TEXT); INSERT INTO t VALUES (1, 'x') RETURNING id, a
WITHOUT ROWID|CREATE TABLE t (a TEXT PRIMARY KEY, b INT) WITHOUT ROWID; INSERT INTO t VALUES ('x', 1); SELECT b FROM t
STRICT tables|CREATE TABLE t (a INT) STRICT; INSERT INTO t VALUES (1); SELECT a FROM t
triggers|CREATE TABLE t (a INT); CREATE TABLE u (a INT); CREATE TRIGGER g AFTER INSERT ON t BEGIN INSERT INTO u VALUES (new.a); END; INSERT INTO t VALUES (5); SELECT a FROM u
PRAGMA|PRAGMA user_version
PRAGMA table_info|CREATE TABLE t (a INT); PRAGMA table_info(t)
sqlite_master|CREATE TABLE t (a INT); SELECT name FROM sqlite_master
ATTACH|ATTACH ':memory:' AS x; SELECT 1
partial index|CREATE TABLE t (a INT); CREATE INDEX i ON t (a) WHERE a > 1; SELECT COUNT(*) FROM t
expression index|CREATE TABLE t (a TEXT); CREATE INDEX i ON t (lower(a)); SELECT COUNT(*) FROM t
COLLATE NOCASE|SELECT 'a' = 'A' COLLATE NOCASE
NULLs sort first|CREATE TABLE t (a INT); INSERT INTO t VALUES (1), (NULL); SELECT a FROM t ORDER BY a
LIKE ignores case|SELECT 'ABC' LIKE 'abc'
GLOB|SELECT 'abc' GLOB 'a*'
truth is 1 and 0|SELECT 1 = 1, 2 > 3
5 == 5|SELECT 5 == 5
'5' + 1|SELECT '5' + 1
5 / 0 is NULL|SELECT 5 / 0
typeof()|SELECT typeof(1), typeof('a'), typeof(NULL)
ifnull()|SELECT ifnull(NULL, 3)
iif()|SELECT iif(1, 'a', 'b')
substr()|SELECT substr('hello', 2, 3)
instr()|SELECT instr('hello', 'l')
printf()|SELECT printf('%05d', 42)
round()|SELECT round(2.567, 2)
hex()|SELECT hex('abc')
blob literal|SELECT length(x'0102')
quote()|SELECT quote('it''s')
group_concat()|SELECT group_concat(x) FROM (SELECT 1 AS x UNION ALL SELECT 2) AS t
total()|SELECT total(x) FROM (SELECT 1 AS x) AS t
strftime()|SELECT strftime('%Y', '2026-05-04')
date()|SELECT date('2026-05-04', '+1 month')
julianday()|SELECT julianday('2026-05-04')
json_extract()|SELECT json_extract('{\"a\": 5}', '$.a')
-> and ->>|SELECT '{\"a\": 5}' ->> 'a'
backquotes|CREATE TABLE `t` (`a` INT); SELECT COUNT(*) FROM `t`
[brackets]|CREATE TABLE [t] ([a] INT); SELECT COUNT(*) FROM [t]
string in double quotes|SELECT \"abc\"
LIMIT 5, 10|SELECT x FROM (SELECT 1 AS x UNION ALL SELECT 2) AS t ORDER BY x LIMIT 1, 5
bare column beside MAX|CREATE TABLE t (a INT, b TEXT); INSERT INTO t VALUES (1, 'x'), (2, 'y'); SELECT MAX(a), b FROM t
UPDATE FROM|CREATE TABLE t (a INT); CREATE TABLE u (b INT); INSERT INTO t VALUES (1); INSERT INTO u VALUES (9); UPDATE t SET a = b FROM u; SELECT a FROM t
window functions|SELECT x, SUM(x) OVER (ORDER BY x) FROM (SELECT 1 AS x UNION ALL SELECT 2) AS t ORDER BY x
recursive CTE|WITH RECURSIVE c(n) AS (SELECT 1 UNION ALL SELECT n + 1 FROM c WHERE n < 3) SELECT n FROM c
subquery without a name|SELECT x FROM (SELECT 1 AS x)
CREATE TABLE IF NOT EXISTS|CREATE TABLE IF NOT EXISTS t (a INT); CREATE TABLE IF NOT EXISTS t (a INT); SELECT COUNT(*) FROM t
ALTER TABLE ADD COLUMN|CREATE TABLE t (a INT); ALTER TABLE t ADD COLUMN b INT DEFAULT 4; INSERT INTO t (a) VALUES (1); SELECT b FROM t
VACUUM|VACUUM; SELECT 1
EXPLAIN QUERY PLAN|EXPLAIN QUERY PLAN SELECT 1
FTS5|CREATE VIRTUAL TABLE t USING fts5(a); SELECT COUNT(*) FROM t
";
fn main() {
    std::thread::Builder::new().stack_size(1 << 28).spawn(|| {
        let (mut yes, mut all, mut no) = (0, 0, vec![]);
        for l in LIST.lines().filter(|l| !l.is_empty()) {
            let (name, sql) = l.split_once('|').unwrap();
            let at = if sql.contains(" END;") { sql.rfind(';').unwrap() + 1 } else { sql.rfind(';').map_or(0, |i| i + 1) };
            let c = Connection::open_in_memory().unwrap();
            c.execute_batch(&sql[..at]).unwrap();
            let want: Vec<String> = {
                let mut s = c.prepare(&sql[at..]).unwrap();
                let n = s.column_count();
                let mut r = s.query([]).unwrap();
                let mut out = vec![];
                while let Some(r) = r.next().unwrap() { out.push((0..n).map(|i| match r.get_ref(i).unwrap() { ValueRef::Null => "NULL".into(), ValueRef::Integer(i) => i.to_string(), ValueRef::Real(f) => format!("{f:?}"), ValueRef::Text(t) => String::from_utf8_lossy(t).into_owned(), ValueRef::Blob(b) => format!("{b:?}") }).collect::<Vec<String>>().join("|")) }
                out
            };
            let mut e = Engine::new();
            let got = e.execute(&sql[..at]).and_then(|_| e.execute(&sql[at..]));
            let got = match got { Err(e) => Err(e.message.chars().take(60).collect::<String>()), Ok(o) => Ok(match o.last() { Some(Outcome::Rows { cols, rows }) => rows.iter().map(|r| r.iter().zip(cols.iter()).map(|(v, c)| if v.is_null() { "NULL".into() } else { v.show(c.1) }).collect::<Vec<_>>().join("|")).collect(), _ => vec![] }) };
            all += 1;
            match got { Ok(g) if g == want => yes += 1, Ok(g) => no.push(format!("{name}: {g:?}, SQLite {want:?}")), Err(m) => no.push(format!("{name}: {m}")) }
        }
        println!("{yes} of {all} the same");
        for n in no { println!("  {n}") }
    }).unwrap().join().unwrap();
}
