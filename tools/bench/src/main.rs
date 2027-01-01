//! slopsql against SQLite: the same SQL text on the same data in one thread, answers compared.
//!
//!   cd tools/bench && cargo run --release [scale]
use rusqlite::{types::ValueRef, Connection};
use slopsql::engine::{Engine, Outcome};
use std::time::Instant;

fn fetch(s: &mut rusqlite::Statement, p: impl rusqlite::Params) -> Vec<String> {
    let n = s.column_count();
    let mut rows = s.query(p).unwrap();
    let mut out = vec![];
    while let Some(r) = rows.next().unwrap() {
        out.push((0..n).map(|i| match r.get_ref(i).unwrap() { ValueRef::Null => "-".into(), ValueRef::Integer(i) => i.to_string(), ValueRef::Text(t) => String::from_utf8_lossy(t).into_owned(), v => format!("{v:?}") }).collect::<Vec<String>>().join("|"));
    }
    out
}
fn lite(c: &Connection, sql: &str) -> Vec<String> { fetch(&mut c.prepare(sql).unwrap_or_else(|e| panic!("{e}: {sql}")), []) }
fn text(o: Outcome) -> Vec<String> {
    match o {
        Outcome::Rows { cols, rows } => rows.iter().map(|r| r.iter().zip(cols.iter()).map(|(v, c)| if v.is_null() { "-".into() } else { v.show(c.1) }).collect::<Vec<_>>().join("|")).collect(),
        Outcome::Done(_) => vec![],
    }
}
fn slop(e: &mut Engine, sql: &str) -> Vec<String> { text(e.step(sql, 0).1.unwrap_or_else(|e| panic!("{e:?}: {sql}"))) }
/// Best of `n` runs, in seconds.
fn time<T>(n: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let mut best = f64::MAX;
    let mut out = None;
    for _ in 0..n { let t = Instant::now(); let r = f(); best = best.min(t.elapsed().as_secs_f64()); out = Some(r) }
    (best, out.unwrap())
}
fn show(s: f64) -> String { if s < 1e-3 { format!("{:.1} us", s * 1e6) } else if s < 1.0 { format!("{:.2} ms", s * 1e3) } else { format!("{s:.2} s") } }

fn run() {
    let k: i64 = std::env::args().nth(1).map_or(1, |x| x.parse().unwrap());
    let (customers, orders) = (10_000 * k, 200_000 * k);
    let c = Connection::open_in_memory().unwrap();
    let mut e = Engine::new();
    slop(&mut e, "VALUES (1)"); // the grammar is loaded on first use
    println!("SQLite {}; {customers} customers, {orders} orders\n", rusqlite::version());
    println!("| | slopsql | SQLite | ratio | fresh parse |\n|---|--:|--:|--:|--:|");
    let line = |name: &str, a: f64, b: f64, parse: Option<f64>| println!("| {name} | {} | {} | {} | {} |", show(a), show(b), if a >= b { format!("{:.1}x slower", a / b) } else { format!("{:.1}x faster", b / a) }, parse.map_or(String::new(), show));

    let num = |n: i64| format!("WITH RECURSIVE g (n) AS (VALUES (1) UNION ALL SELECT n + 1 FROM g WHERE n < {n})");
    for s in ["CREATE TABLE customers (id INTEGER PRIMARY KEY, name VARCHAR(30) NOT NULL, region INTEGER NOT NULL)", "CREATE TABLE orders (id INTEGER PRIMARY KEY, customer INTEGER NOT NULL REFERENCES customers, day INTEGER NOT NULL, cents INTEGER NOT NULL, note VARCHAR(40))"] { lite(&c, s); slop(&mut e, s); }
    lite(&c, "PRAGMA foreign_keys = ON");
    // whole-script statements
    let mut once = |name: &str, sql: &str, reps: usize| {
        let (a, x) = time(reps, || slop(&mut e, sql));
        let (b, y) = time(reps, || lite(&c, sql));
        let (mut x2, mut y2) = (x.clone(), y.clone());
        x2.sort(); y2.sort();
        assert!(x2 == y2, "{name}: different answers\n{:?}\n{:?}", &x[..x.len().min(5)], &y[..y.len().min(5)]);
        line(name, a, b, Some(time(3, || slopsql::mixed_fresh(sql, 0).is_ok()).0));
    };
    once(&format!("insert {customers} rows, one statement"), &format!("INSERT INTO customers {} SELECT n, 'customer ' || n, (n * 7919) % 50 FROM g", num(customers)), 1);
    once(&format!("insert {orders} rows, one statement"), &format!("INSERT INTO orders {} SELECT n, (n % 100003 * 7919) % {customers} + 1, (n % 100003 * 31) % 3650, (n % 10007 * 104729) % 100000, 'note ' || (n % 1000) FROM g", num(orders)), 1);
    once("create an index", "CREATE INDEX orders_customer ON orders (customer)", 1);
    once("create a second index", "CREATE INDEX orders_day ON orders (day, cents)", 1);
    once("count rows", "SELECT COUNT(*) FROM orders", 5);
    once("filter without an index, then sum", "SELECT COUNT(*), SUM(cents) FROM orders WHERE cents < 5000", 5);
    once("text search (LIKE)", "SELECT COUNT(*) FROM orders WHERE note LIKE '%99%'", 5);
    once("range on an index (1%)", "SELECT COUNT(*), SUM(cents) FROM orders WHERE day BETWEEN 100 AND 136", 5);
    once("group by", "SELECT day, COUNT(*), SUM(cents), MAX(cents) FROM orders GROUP BY day", 5);
    once("join everything, then group", "SELECT c.region, COUNT(*), SUM(o.cents) FROM orders o JOIN customers c ON c.id = o.customer GROUP BY c.region", 5);
    once("join through an index", "SELECT c.name, o.id, o.cents FROM customers c JOIN orders o ON o.customer = c.id WHERE c.id BETWEEN 500 AND 520", 5);
    once("correlated EXISTS", "SELECT COUNT(*) FROM customers c WHERE EXISTS (SELECT 1 FROM orders o WHERE o.customer = c.id AND o.cents > 99000)", 3);
    once("top 10 without an index", "SELECT id, cents FROM orders ORDER BY cents DESC, id LIMIT 10", 5);
    once("top 10 from an index", "SELECT id, day, cents FROM orders ORDER BY day DESC, cents DESC LIMIT 10", 5);
    once("highest value from an index", "SELECT MAX(day) FROM orders", 5);
    once("window function", "SELECT MAX(r) FROM (SELECT RANK() OVER (PARTITION BY customer ORDER BY cents DESC, id) AS r FROM orders) AS t", 3);
    once("sort everything", "SELECT MAX(x) FROM (SELECT note || id AS x FROM orders ORDER BY note, id LIMIT 1000000) AS t", 3);

    once("copy a table", "CREATE TABLE copy AS SELECT * FROM orders", 1);
    once("update every row", "UPDATE copy SET cents = cents + 1", 1);
    once("delete half the rows", "DELETE FROM copy WHERE id % 2 = 0", 1);

    // many small statements; times are per statement
    let mut many = |name: &str, n: i64, f: &dyn Fn(i64) -> String, tx: bool| {
        let sql: Vec<String> = (0..n).map(|i| f(i * 7919 % n)).collect();
        if tx { slop(&mut e, "BEGIN"); lite(&c, "BEGIN"); }
        let (a, x) = time(1, || sql.iter().flat_map(|s| slop(&mut e, s)).collect::<Vec<_>>());
        let (b, y) = time(1, || sql.iter().flat_map(|s| lite(&c, s)).collect::<Vec<_>>());
        if tx { slop(&mut e, "COMMIT"); lite(&c, "COMMIT"); }
        let (mut x, mut y) = (x, y);
        x.sort(); y.sort();
        assert!(x == y, "{name}: different answers");
        let p = time(1, || sql.iter().filter(|s| slopsql::mixed_fresh(s, 0).is_ok()).count()).0;
        line(name, a / n as f64, b / n as f64, Some(p / n as f64));
    };
    many("select by primary key, each", 5000, &|i| format!("SELECT * FROM orders WHERE id = {}", i * 37 % orders + 1), false);
    many("select by index, each", 2000, &|i| format!("SELECT id, cents FROM orders WHERE customer = {}", i % customers + 1), false);
    many("insert, each", 5000, &|i| format!("INSERT INTO orders VALUES ({}, {}, {}, {i}, 'new')", orders + 1 + i, i % customers + 1, i % 3650), true);
    many("update by key, each", 5000, &|i| format!("UPDATE orders SET cents = cents + 1 WHERE id = {}", i * 37 % orders + 1), true);
    many("delete by key, each", 5000, &|i| format!("DELETE FROM orders WHERE id = {}", orders + 1 + i), true);

    // the same with statements both sides prepare once
    let mut ready = |name: &str, n: i64, sql: &str, f: &dyn Fn(i64) -> Vec<i64>| {
        let args: Vec<Vec<i64>> = (0..n).map(|i| f(i * 7919 % n)).collect();
        slop(&mut e, "BEGIN"); lite(&c, "BEGIN");
        let p = e.prepare(sql).unwrap();
        let (a, mut x) = time(1, || { let mut out = vec![]; for v in &args { let v: Vec<slopsql::engine::Value> = v.iter().map(|i| (*i).into()).collect(); out.extend(text(e.run_prepared(&p, &v).unwrap())) } out });
        let mut q = c.prepare(sql).unwrap();
        let (b, mut y) = time(1, || { let mut out = vec![]; for v in &args { out.extend(fetch(&mut q, rusqlite::params_from_iter(v))) } out });
        slop(&mut e, "COMMIT"); lite(&c, "COMMIT");
        x.sort(); y.sort();
        assert!(x == y, "{name}: different answers");
        line(name, a / n as f64, b / n as f64, None);
    };
    ready("prepared: select by primary key, each", 20000, "SELECT * FROM orders WHERE id = ?", &|i| vec![i * 37 % orders + 1]);
    ready("prepared: select by index, each", 5000, "SELECT id, cents FROM orders WHERE customer = ?", &|i| vec![i % customers + 1]);
    ready("prepared: insert, each", 20000, "INSERT INTO orders VALUES (?, ?, ?, ?, 'new')", &|i| vec![orders + 1 + i, i % customers + 1, i % 3650, i]);
    ready("prepared: update by key, each", 20000, "UPDATE orders SET cents = cents + ? WHERE id = ?", &|i| vec![1, i * 37 % orders + 1]);
    ready("prepared: delete by key, each", 20000, "DELETE FROM orders WHERE id = ?", &|i| vec![orders + 1 + i]);
    drop((c, e));

    // durable commits
    let dir = std::env::current_dir().unwrap().join("target");
    let (p, q) = (dir.join("bench.slopsql"), dir.join("bench.sqlite"));
    let clean = || for f in [&p, &q] { for x in ["", "-wal", "-shm", "-journal"] { let _ = std::fs::remove_file(format!("{}{x}", f.display())); } };
    clean();
    let n = 500;
    let make = "CREATE TABLE t (id INTEGER PRIMARY KEY, s VARCHAR(40))";
    let sql: Vec<String> = (0..n).map(|i| format!("INSERT INTO t VALUES ({i}, 'some text {i}')")).collect();
    let mut e = Engine::open(&p).unwrap();
    slop(&mut e, make);
    let a = time(1, || for s in &sql { slop(&mut e, s); }).0;
    for mode in ["WAL", "DELETE"] {
        clean_lite(&q);
        let c = Connection::open(&q).unwrap();
        lite(&c, &format!("PRAGMA journal_mode = {mode}"));
        lite(&c, "PRAGMA synchronous = FULL");
        lite(&c, make);
        let b = time(1, || for s in &sql { lite(&c, s); }).0;
        line(&format!("insert and commit to disk, each (SQLite {mode})"), a / n as f64, b / n as f64, None);
    }
    drop(e);
    clean();
}
fn clean_lite(q: &std::path::Path) { for x in ["", "-wal", "-shm", "-journal"] { let _ = std::fs::remove_file(format!("{}{x}", q.display())); } }
fn main() { std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap().join().unwrap() }
