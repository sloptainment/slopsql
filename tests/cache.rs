//! A parse taken from the cache must equal a fresh one, node for node and error for error.
//! Set SLOPSQL_CORPUS to a file of NUL-separated statements to try those too.
use slopsql::{earley::Tree, mixed, mixed_fresh, Error};
use std::rc::Rc;

const BASE: &[&str] = &[
    "SELECT * FROM t WHERE id = 5", "SELECT a, 'x', 1.5 FROM t WHERE a IN (1, 2, 3) AND s LIKE 'a%' ORDER BY 1 LIMIT 10;",
    "INSERT INTO t VALUES (1, 'a', 2.5, NULL), (2, 'b', .5, DEFAULT)", "UPDATE t SET a = a + 1, s = s || 'z' WHERE id = 7;", "DELETE FROM t WHERE d < DATE '2024-02-29'",
    "SELECT DATE '2024-01-01', TIME '10:20:30', TIMESTAMP '2024-01-01 10:20:30', INTERVAL '1' DAY, INTERVAL '1-2' YEAR TO MONTH, INTERVAL - '3 10' DAY TO HOUR",
    "SELECT INTERVAL '5' MINUTE (2), CAST('5' AS VARCHAR(10)), CAST(1 AS NUMERIC(8, 2))", "CREATE TABLE t (a INTEGER DEFAULT 5, b VARCHAR(20) CHECK (b <> 'q'), c NUMERIC(8,2), d TIME(3))",
    "SELECT a[1], b[2:3] FROM t", "SELECT 'a' 'b' FROM t", "SELECT 'a'\n'b' FROM t", "SELECT SUBSTRING('abc' FROM 2 FOR 1), POSITION('b' IN 'abc')", "SELECT 1 AS a, 2 b, '3' c",
    "SELECT JSON_VALUE(j, '$.a[0]' RETURNING INTEGER) FROM t", "SELECT x FROM t FETCH FIRST 5 ROWS ONLY", "SELECT x FROM t OFFSET 5 ROWS FETCH NEXT 10 PERCENT ROWS WITH TIES",
    "SELECT SUM(a) OVER (ORDER BY b ROWS BETWEEN 2 PRECEDING AND 3 FOLLOWING) FROM t", "SELECT X'AB', N'x', U&'x' UESCAPE '!', E'a\\'b', $$x$$", "SELECT '1'::INTEGER + 1", "SELECT 1e5, 1e-5, 0x1F, 1_000",
    "SELECT * FROM t WHERE ts > TIMESTAMP '2020-01-01 00:00:00' + INTERVAL '90' DAY AND n BETWEEN -1 AND 1", "SELECT CASE a WHEN 1 THEN 'x' ELSE 'y' END FROM t", "VALUES (1, '2'), (3, '4');",
    "SELECT JSON_OBJECT('a' VALUE 1, 'b' VALUE '2')", "SELECT EXTRACT(YEAR FROM DATE '2020-05-05')", "SELECT '5' YEAR, '1' MONTH", "CREATE SEQUENCE s START WITH 5 INCREMENT BY 2 MAXVALUE 100", "SET TIME ZONE '5'",
    "CREATE PROCEDURE p () BEGIN ATOMIC DELETE FROM t WHERE a = 1; DELETE FROM t WHERE a = 2; END;", "SELECT \"a 1\" FROM \"t;'5\" WHERE b = 5; SELECT 2",
];
const NUMBERS: &[&str] = &["0", "1", "5", "7", "42", "77", "01", "007", "000", "100", "123", "99999999999999999999", "1.5", "0.0", "1.", ".5", "1..2", "1e5", "1E-7", "0x1F", "0b1", "1_000", "5K", "2 3"];
const STRINGS: &[&str] = &["''", "'a'", "'a''b'", "'1'", "'-7'", "'1-2'", "'3 10'", "'2023-02-28'", "'2023-02-30'", "'2024-1-1'", "'23:59:59'", "'25:00:00'", "'2024-01-01 10:20:30.5'", "'x;y'", "'--'", "'/*'", "'\u{e9}\u{1F600}'", "'$.b'", "'a\nb'", "'a' 'b'", "'a'\n 'b'", "'a' --c\n 'b'", "E'x\\''", "N'x'", "'\"'"];
const SPACES: &[&str] = &[" ", "  ", "\n", "\t", "\r\n ", "\u{b}", "\u{a0}", " /* c */ ", " -- c\n"];

/// Numbers, strings, spaces and everything else, good enough for making variants.
fn pieces(s: &str) -> Vec<(u8, &str)> {
    let b = s.as_bytes();
    let (mut i, mut out) = (0, vec![]);
    while i < b.len() {
        let a = i;
        let kind = match b[i] {
            b'\'' => { i += 1; while i < b.len() && b[i] != b'\'' { i += 1 } i = (i + 1).min(b.len()); 2 }
            c if c.is_ascii_digit() => { while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'.') { i += 1 } 1 }
            c if c.is_ascii_whitespace() => { while i < b.len() && b[i].is_ascii_whitespace() { i += 1 } 3 }
            c if c.is_ascii_alphabetic() || c == b'_' || c >= 128 => { while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] >= 128) { i += 1 } 0 }
            _ => { i += 1; 0 }
        };
        out.push((kind, &s[a..i]));
    }
    out
}
fn same(a: &Result<Tree, Error>, b: &Result<Tree, Error>) -> bool {
    match (a, b) {
        (Ok(a), Ok(b)) => a.end == b.end && a.nodes.len() == b.nodes.len() && a.links == b.links && a.nodes.iter().zip(&b.nodes).all(|(x, y)| format!("{x:?}") == format!("{y:?}")),
        (Err(a), Err(b)) => a == b,
        _ => false,
    }
}

#[test]
fn cached_parses_equal_fresh_ones() {
    let extra = std::env::var("SLOPSQL_CORPUS").map(|f| std::fs::read_to_string(f).unwrap()).unwrap_or_default();
    let rounds = if extra.is_empty() { 300 } else { 6 };
    let mut x = 0x9E37_79B9_7F4A_7C15u64;
    let mut r = |n: usize| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x >> 20) as usize % n };
    let (mut hits, mut tried, mut valid) = (0, 0, 0);
    for s in BASE.iter().copied().chain(extra.split('\0').filter(|s| !s.is_empty() && s.len() < 2000)) {
        let p = pieces(s);
        let mut seen: Vec<Rc<[u32]>> = mixed(s, 0).ok().map(|t| t.links).into_iter().collect();
        for _ in 0..rounds {
            // mostly change a few pieces, so that variants share shapes
            let odds = [2, 4, 12][r(3)];
            let wild = r(4) == 0;
            let v: String = p.iter().map(|(k, t)| {
                if *k == 0 || r(odds) != 0 { return t.to_string() }
                match k { 1 => NUMBERS[r(if wild { NUMBERS.len() } else { 13 })], 2 => STRINGS[r(if wild { STRINGS.len() } else { 18 })], _ => SPACES[r(if wild { SPACES.len() } else { 6 })] }.to_string()
            }).collect();
            // not always at the start of the text, nor at its end
            let (pre, post) = (["", "", "VALUES ('q');"][r(3)], ["", "", ";", "; VALUES (1);", ";x"][r(5)]);
            let text = format!("{pre}{v}{post}");
            let (a, b) = (mixed(&text, pre.len()), mixed_fresh(&text, pre.len()));
            assert!(same(&a, &b), "different parse of {text:?}\ncached: {:?}\nfresh:  {:?}", a.map(|t| t.dump(&text, false)), b.map(|t| t.dump(&text, false)));
            tried += 1;
            if let Ok(t) = a {
                valid += 1;
                if seen.iter().any(|l| Rc::ptr_eq(l, &t.links)) { hits += 1 } else { seen.push(t.links) }
            }
        }
    }
    println!("{tried} variants, {valid} valid, {hits} from the cache");
    assert!(hits * 4 > valid, "the cache is hardly used: {hits} of {valid}");
}
