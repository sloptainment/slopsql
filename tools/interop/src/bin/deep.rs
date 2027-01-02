//! Statements that go very deep, on a stack of `kB` (1024): each must be answered or refused, by all parts of slopsql.
//!
//!   cargo run --release --bin deep [kB]
use slopsql::lite::Conn;
use std::process::Command;
fn cases() -> Vec<(&'static str, Box<dyn Fn(usize) -> String>)> {
    fn r(s: &str, n: usize) -> String { s.repeat(n) }
    vec![
        ("parentheses", Box::new(|n| format!("SELECT {}1{}", r("(", n), r(")", n)))),
        ("NOT", Box::new(|n| format!("SELECT {}1", r("NOT ", n)))),
        ("minus", Box::new(|n| format!("SELECT {}1", r("- ", n)))),
        ("tilde", Box::new(|n| format!("SELECT {}1", r("~", n)))),
        ("sum", Box::new(|n| format!("SELECT 1{}", r(" + 1", n)))),
        ("AND", Box::new(|n| format!("SELECT * FROM t WHERE a = 1{}", r(" AND a = 1", n)))),
        ("OR", Box::new(|n| format!("SELECT * FROM t WHERE a = 1{}", r(" OR a = 2", n)))),
        ("concatenation", Box::new(|n| format!("SELECT 'a'{}", r(" || 'a'", n)))),
        ("power of brackets", Box::new(|n| format!("SELECT {}1{}", r("(1 + ", n), r(")", n)))),
        ("calls", Box::new(|n| format!("SELECT {}1{}", r("abs(", n), r(")", n)))),
        ("CASE", Box::new(|n| format!("SELECT {}1{}", r("CASE WHEN 1 THEN ", n), r(" END", n)))),
        ("CAST", Box::new(|n| format!("SELECT {}1{}", r("CAST(", n), r(" AS INT)", n)))),
        ("subqueries", Box::new(|n| format!("SELECT {}1{}", r("(SELECT ", n), r(")", n)))),
        ("FROM", Box::new(|n| format!("SELECT * FROM {}t{}", r("(SELECT * FROM ", n), r(")", n)))),
        ("EXISTS", Box::new(|n| format!("SELECT {}1{}", r("EXISTS (SELECT ", n), r(")", n)))),
        ("IN", Box::new(|n| format!("SELECT {}1{}", r("1 IN (", n), r(")", n)))),
        ("UNION", Box::new(|n| format!("SELECT 1{}", r(" UNION SELECT 1", n)))),
        ("UNION ALL", Box::new(|n| format!("SELECT 1{}", r(" UNION ALL SELECT 1", n)))),
        ("joins", Box::new(|n| format!("SELECT 1 FROM t{}", r(", t", n)))),
        ("joins in brackets", Box::new(|n| format!("SELECT 1 FROM {}t{}", r("(", n), r(")", n)))),
        ("COLLATE", Box::new(|n| format!("SELECT 'a'{}", r(" COLLATE NOCASE", n)))),
        ("IS NULL", Box::new(|n| format!("SELECT 1{}", r(" ISNULL", n)))),
        ("values", Box::new(|n| format!("INSERT INTO t VALUES (1, 2){}", r(", (1, 2)", n)))),
        ("list", Box::new(|n| format!("SELECT a IN (1{}) FROM t", r(", 1", n)))),
        ("columns", Box::new(|n| format!("SELECT 1{}", r(", 1", n)))),
        ("WITH", Box::new(|n| format!("WITH a0 AS (SELECT 1){} SELECT * FROM a{n}", (1..=n).map(|i| format!(", a{i} AS (SELECT * FROM a{})", i - 1)).collect::<String>()))),
        ("WITH in WITH", Box::new(|n| format!("{}SELECT 1{}", r("WITH a AS (", n), r(") SELECT * FROM a", n)))),
        ("EXPLAIN", Box::new(|n| format!("{}SELECT 1", r("EXPLAIN ", n)))),
        ("JSON", Box::new(|n| format!("SELECT json('{}{}')", r("[", n), r("]", n)))),
        ("JSON path", Box::new(|n| format!("SELECT json_set('{{}}', '${}', 1)", r(".a", n)))),
        ("LIKE", Box::new(|n| format!("SELECT '{}' LIKE '{}b'", r("a", n), r("%a", n.min(5000))))),
        ("comments", Box::new(|n| format!("SELECT {}1", r("/* */", n)))),
        ("statements", Box::new(|n| r("SELECT 1;", n))),
        ("arrows", Box::new(|n| format!("SELECT '{{}}'{}", r(" -> 'a'", n)))),
        ("BETWEEN", Box::new(|n| format!("SELECT 1{}", r(" BETWEEN 0 AND 1", n)))),
        ("rows", Box::new(|n| format!("SELECT {}1, 2{}", r("(", n), r(")", n)))),
        ("check", Box::new(|n| format!("CREATE TABLE z{n} (a CHECK ({}1{}))", r("(", n), r(")", n)))),
        ("index", Box::new(|n| format!("CREATE INDEX zi{n} ON t (a{})", r(" + 1", n)))),
        ("triggers", Box::new(|n| format!("PRAGMA recursive_triggers = 1; CREATE TRIGGER g AFTER INSERT ON t WHEN new.a < {n} BEGIN INSERT INTO t VALUES (new.a + 1, 0); END; INSERT INTO t VALUES (2, 2)"))),
        ("cascade", Box::new(|n| format!("PRAGMA foreign_keys = 1; CREATE TABLE f (a INTEGER PRIMARY KEY, b REFERENCES f ON DELETE CASCADE); INSERT INTO f WITH RECURSIVE c (x) AS (SELECT 1 UNION ALL SELECT x + 1 FROM c WHERE x < {n}) SELECT x, nullif(x - 1, 0) FROM c; DELETE FROM f WHERE a = 1"))),
        ("views", Box::new(|n| format!("CREATE VIEW v0 AS SELECT 1 AS a; {} SELECT * FROM v{n}", (1..=n.min(1000)).map(|i| format!("CREATE VIEW v{i} AS SELECT a + 1 AS a FROM v{};", i - 1)).collect::<String>()))),
        ("deep view", Box::new(|n| format!("CREATE VIEW v AS SELECT {}1{} AS a; SELECT * FROM v; SELECT a + 1 FROM v; DROP VIEW v; SELECT 1", r("(", n), r(")", n)))),
        ("type", Box::new(|n| format!("CREATE TABLE y{n} (a {})", r("a ", n)))),
    ]
}
fn one(which: usize, n: usize, how: &str) {
    let sql = cases()[which].1(n);
    match how {
        "lite" => { let mut c = Conn::memory(); c.execute("CREATE TABLE t (a, b); INSERT INTO t VALUES (1, 2)").unwrap(); let s = c.interrupter(); std::thread::spawn(move || { std::thread::sleep(std::time::Duration::from_secs(10)); s.store(true, std::sync::atomic::Ordering::Relaxed) }); let _ = c.execute(&sql); let _ = c.execute("SELECT * FROM sqlite_master"); }
        "sqlite" => { let c = rusqlite::Connection::open_in_memory().unwrap(); c.execute_batch("CREATE TABLE t (a, b); INSERT INTO t VALUES (1, 2)").unwrap(); println!("{}", match c.prepare(&sql) { Ok(_) => "ok".into(), Err(e) => e.to_string().chars().take(70).collect::<String>() }) }
        "parse" => { if n <= 5000 { std::thread::Builder::new().stack_size(1 << 28).spawn(move || drop(slopsql::mixed(&sql, 0))).unwrap().join().unwrap() } }
        _ => { let mut d = slopsql::engine::Engine::new(); let _ = d.execute("CREATE TABLE t (a INT, b INT); INSERT INTO t VALUES (1, 2)"); let _ = d.execute(&sql); }
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() > 4 { let (w, n, how) = (a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].clone()); std::thread::Builder::new().stack_size(a[1].parse::<usize>().unwrap() << 10).spawn(move || one(w, n, &how)).unwrap().join().unwrap(); std::process::exit(0) }
    let kb = a.get(1).cloned().unwrap_or("1024".into());
    let (mut n, mut bad) = (0, 0);
    for how in ["lite", "parse", "engine"] { for (w, (name, _)) in cases().iter().enumerate().filter(|(_, (n, _))| a.get(2).is_none_or(|o| o == n)) { for depth in [90, 400, 900, 5000, 60000] {
        // the full grammars take time by the square of some of these
        if how != "lite" && depth > 900 && ["concatenation", "arrows", "UNION", "UNION ALL", "values", "CASE", "joins"].contains(name) { continue }
        n += 1;
        let t = std::time::Instant::now();
        let o = Command::new("timeout").args(["40"]).arg(std::env::current_exe().unwrap()).args([&kb, &w.to_string(), &depth.to_string(), how]).output().unwrap();
        if o.status.code() != Some(0) { bad += 1; println!("{how}: {name} {depth} deep: {:?} after {:.1?}: {}", o.status.code(), t.elapsed(), String::from_utf8_lossy(&o.stderr).lines().find(|l| !l.is_empty()).unwrap_or("")); break }
        if t.elapsed().as_secs() > 12 { println!("{how}: {name} {depth} deep: {:.1?}", t.elapsed()) }
    } } }
    println!("{n} deep statements on {kb} kB: {bad} crashes");
    if bad > 0 { std::process::exit(1) }
}
