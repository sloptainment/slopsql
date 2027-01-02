//! slopsql's SQLite mode against SQLite, on SQLite database files: the same SQL, answers compared.
//!
//!   cd tools/bench && cargo run --release --bin files [memory] [scale] [only NAME]
use rusqlite::{types::ValueRef, Connection};
use slopsql::{lite::Conn, sqlite::Cell};
use std::time::Instant;

fn fetch(s: &mut rusqlite::Statement, p: impl rusqlite::Params) -> Vec<Vec<Cell>> {
    let n = s.column_count();
    let mut rows = s.query(p).unwrap();
    let mut out = vec![];
    while let Some(r) = rows.next().unwrap() { out.push((0..n).map(|i| match r.get_ref(i).unwrap() { ValueRef::Null => Cell::Null, ValueRef::Integer(i) => Cell::Int(i), ValueRef::Real(f) => Cell::Real(f), ValueRef::Text(t) => Cell::Text(t.into()), ValueRef::Blob(t) => Cell::Blob(t.into()) }).collect()) }
    out
}
fn theirs(c: &Connection, sql: &str) -> Vec<Vec<Cell>> { fetch(&mut c.prepare(sql).unwrap_or_else(|e| panic!("{e}: {sql}")), []) }
fn ours(e: &mut Conn, sql: &str) -> Vec<slopsql::lite::Row> { e.query(sql, &[]).unwrap_or_else(|e| panic!("{}: {sql}", e.message)).rows }
fn time<T>(n: usize, mut f: impl FnMut() -> T) -> (f64, T) {
    let (mut best, mut out) = (f64::MAX, None);
    for _ in 0..n { let t = Instant::now(); let r = f(); best = best.min(t.elapsed().as_secs_f64()); out = Some(r) }
    (best, out.unwrap())
}
fn show(s: f64) -> String { if s < 1e-3 { format!("{:.1} us", s * 1e6) } else if s < 1.0 { format!("{:.2} ms", s * 1e3) } else { format!("{s:.2} s") } }
fn line(name: &str, a: f64, b: f64) { println!("| {name} | {} | {} | {} |", show(a), show(b), if a >= b { format!("{:.1}x slower", a / b) } else { format!("{:.1}x faster", b / a) }) }
fn same(name: &str, x: &[slopsql::lite::Row], y: &[Vec<Cell>]) {
    let f = |v: &[Cell]| format!("{v:?}");
    let (mut x, mut y): (Vec<String>, Vec<String>) = (x.iter().map(|r| f(r)).collect(), y.iter().map(|r| f(r)).collect());
    x.sort(); y.sort();
    assert!(x == y, "{name}: different answers\n{:?}\n{:?}", &x[..x.len().min(5)], &y[..y.len().min(5)]);
}

fn run() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let memory = args.iter().any(|a| a == "memory");
    let k: i64 = args.iter().find_map(|a| a.parse().ok()).unwrap_or(1);
    let (customers, orders) = (10_000 * k, 200_000 * k);
    let dir = std::env::temp_dir();
    let (p, q) = (dir.join("bench-a.db"), dir.join("bench-b.db"));
    let clean = || for f in [&p, &q] { for x in ["", "-wal", "-shm", "-journal"] { let _ = std::fs::remove_file(format!("{}{x}", f.display())); } };
    clean();
    let (c, mut e) = if memory { (Connection::open_in_memory().unwrap(), Conn::memory()) } else { (Connection::open(&q).unwrap(), Conn::open(&p).unwrap_or_else(|e| panic!("{}", e.message))) };
    println!("SQLite {}; {customers} customers, {orders} orders, {}\n\n| | slopsql | SQLite | ratio |\n|---|--:|--:|--:|", rusqlite::version(), if memory { "in memory" } else { "a file each" });
    let num = |n: i64| format!("WITH RECURSIVE g (n) AS (VALUES (1) UNION ALL SELECT n + 1 FROM g WHERE n < {n})");
    for s in ["CREATE TABLE customers (id INTEGER PRIMARY KEY, name VARCHAR(30) NOT NULL, region INTEGER NOT NULL)", "CREATE TABLE orders (id INTEGER PRIMARY KEY, customer INTEGER NOT NULL REFERENCES customers, day INTEGER NOT NULL, cents INTEGER NOT NULL, note VARCHAR(20))", "PRAGMA foreign_keys = ON"] { ours(&mut e, s); theirs(&c, s); }
    let mut once = |name: &str, sql: &str, reps: usize| {
        let (a, x) = time(reps, || ours(&mut e, sql));
        let (b, y) = time(reps, || theirs(&c, sql));
        same(name, &x, &y);
        line(name, a, b);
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

    let mut many = |name: &str, n: i64, f: &dyn Fn(i64) -> String, tx: bool| {
        let sql: Vec<String> = (0..n).map(|i| f(i * 7919 % n)).collect();
        if tx { ours(&mut e, "BEGIN"); theirs(&c, "BEGIN"); }
        let (a, x) = time(1, || sql.iter().flat_map(|s| ours(&mut e, s)).collect::<Vec<_>>());
        let (b, y) = time(1, || sql.iter().flat_map(|s| theirs(&c, s)).collect::<Vec<_>>());
        if tx { ours(&mut e, "COMMIT"); theirs(&c, "COMMIT"); }
        same(name, &x, &y);
        line(name, a / n as f64, b / n as f64);
    };
    many("select by primary key, each", 5000, &|i| format!("SELECT * FROM orders WHERE id = {}", i * 37 % orders + 1), false);
    many("select by index, each", 2000, &|i| format!("SELECT id, cents FROM orders WHERE customer = {}", i % customers + 1), false);
    many("insert, each", 5000, &|i| format!("INSERT INTO orders VALUES ({}, {}, {}, {i}, 'new')", orders + 1 + i, i % customers + 1, i % 3650), true);
    many("update by key, each", 5000, &|i| format!("UPDATE orders SET cents = cents + 1 WHERE id = {}", i * 37 % orders + 1), true);
    many("delete by key, each", 5000, &|i| format!("DELETE FROM orders WHERE id = {}", orders + 1 + i), true);

    let mut ready = |name: &str, n: i64, sql: &str, f: &dyn Fn(i64) -> Vec<i64>, tx: bool| {
        let args: Vec<Vec<i64>> = (0..n).map(|i| f(i * 7919 % n)).collect();
        if tx { ours(&mut e, "BEGIN"); theirs(&c, "BEGIN"); }
        let mut p = e.prepare(sql).unwrap_or_else(|e| panic!("{}", e.message));
        let (a, x) = time(1, || { let mut out = vec![]; for v in &args { let v: Vec<Cell> = v.iter().map(|i| Cell::Int(*i)).collect(); out.extend(e.run_prepared(&mut p, &v).unwrap_or_else(|e| panic!("{}", e.message)).rows) } out });
        let mut q = c.prepare(sql).unwrap();
        let (b, y) = time(1, || { let mut out = vec![]; for v in &args { out.extend(fetch(&mut q, rusqlite::params_from_iter(v))) } out });
        drop(q);
        if tx { ours(&mut e, "COMMIT"); theirs(&c, "COMMIT"); }
        same(name, &x, &y);
        line(name, a / n as f64, b / n as f64);
    };
    ready("prepared: select by primary key, each", 20000, "SELECT * FROM orders WHERE id = ?", &|i| vec![i * 37 % orders + 1], true);
    ready("prepared: select by index, each", 5000, "SELECT id, cents FROM orders WHERE customer = ?", &|i| vec![i % customers + 1], true);
    ready("prepared: insert, each", 20000, "INSERT INTO orders VALUES (?, ?, ?, ?, 'new')", &|i| vec![orders + 1 + i, i % customers + 1, i % 3650, i], true);
    ready("prepared: update by key, each", 20000, "UPDATE orders SET cents = cents + ? WHERE id = ?", &|i| vec![1, i * 37 % orders + 1], true);
    ready("prepared: delete by key, each", 20000, "DELETE FROM orders WHERE id = ?", &|i| vec![orders + 1 + i], true);
    if !memory { ready("insert and commit to disk, each", 300, "INSERT INTO orders VALUES (?, ?, ?, ?, 'new')", &|i| vec![orders + 1 + i, i % customers + 1, i % 3650, i], false); }
    let ok = ours(&mut e, "PRAGMA integrity_check");
    assert!(matches!(&ok[0][0], Cell::Text(t) if t[..] == b"ok"[..]));
    drop((c, e));
    if !memory { let c = Connection::open(&p).unwrap(); let r: String = c.query_row("PRAGMA integrity_check", [], |r| r.get(0)).unwrap(); println!("\nslopsql's file, checked by SQLite: {r}") }
    clean();
}
fn main() { std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap().join().unwrap() }
