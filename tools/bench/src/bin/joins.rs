//! Joins over the same tables written in every order, on slopsql and SQLite.
//!
//!   cd tools/bench && cargo run --release --bin joins
use rusqlite::{types::ValueRef, Connection};
use slopsql::engine::{Engine, Outcome};
use std::time::Instant;

fn lite(c: &Connection, sql: &str) -> Vec<String> {
    let mut s = c.prepare(sql).unwrap_or_else(|e| panic!("{e}: {sql}"));
    let n = s.column_count();
    let mut rows = s.query([]).unwrap();
    let mut out = vec![];
    while let Some(r) = rows.next().unwrap() { out.push((0..n).map(|i| match r.get_ref(i).unwrap() { ValueRef::Null => "-".into(), ValueRef::Integer(i) => i.to_string(), ValueRef::Text(t) => String::from_utf8_lossy(t).into_owned(), v => format!("{v:?}") }).collect::<Vec<String>>().join("|")) }
    out
}
fn slop(e: &mut Engine, sql: &str) -> Vec<String> {
    match e.step(sql, 0).1.unwrap_or_else(|e| panic!("{e:?}: {sql}")) {
        Outcome::Rows { cols, rows } => rows.iter().map(|r| r.iter().zip(cols.iter()).map(|(v, c)| if v.is_null() { "-".into() } else { v.show(c.1) }).collect::<Vec<_>>().join("|")).collect(),
        Outcome::Done(_) => vec![],
    }
}
fn orders(v: &[&str]) -> Vec<Vec<String>> {
    if v.len() < 2 { return vec![v.iter().map(|s| s.to_string()).collect()] }
    (0..v.len()).flat_map(|i| { let mut r = v.to_vec(); let x = r.remove(i); orders(&r).into_iter().map(move |mut o| { o.insert(0, x.to_string()); o }) }).collect()
}
fn run() {
    let (c, mut e) = (Connection::open_in_memory().unwrap(), Engine::new());
    let g = |n: i64| format!("WITH RECURSIVE g (n) AS (VALUES (1) UNION ALL SELECT n + 1 FROM g WHERE n < {n})");
    for s in [
        "CREATE TABLE region (id INTEGER PRIMARY KEY, rname VARCHAR(20))".into(),
        "CREATE TABLE customer (id INTEGER PRIMARY KEY, region INTEGER, cname VARCHAR(20))".into(),
        "CREATE TABLE product (id INTEGER PRIMARY KEY, kind INTEGER, pname VARCHAR(20))".into(),
        "CREATE TABLE orders (id INTEGER PRIMARY KEY, customer INTEGER, day INTEGER)".into(),
        "CREATE TABLE item (id INTEGER PRIMARY KEY, orders INTEGER, product INTEGER, qty INTEGER)".into(),
        format!("INSERT INTO region {} SELECT n, 'region ' || n FROM g", g(20)),
        format!("INSERT INTO customer {} SELECT n, n % 20 + 1, 'customer ' || n FROM g", g(2000)),
        format!("INSERT INTO product {} SELECT n, n % 50, 'product ' || n FROM g", g(1000)),
        format!("INSERT INTO orders {} SELECT n, n * 7 % 2000 + 1, n % 365 FROM g", g(20000)),
        format!("INSERT INTO item {} SELECT n, n * 11 % 20000 + 1, n * 13 % 1000 + 1, n % 9 FROM g", g(100000)),
        "CREATE INDEX o_c ON orders (customer)".into(), "CREATE INDEX i_o ON item (orders)".into(), "CREATE INDEX i_p ON item (product)".into(),
    ] { lite(&c, &s); slop(&mut e, &s); }
    println!("| join | slopsql best order | slopsql worst order | SQLite best | SQLite worst |\n|---|--:|--:|--:|--:|");
    for (name, tables, cond) in [
        ("one customer's items, 4 tables", vec!["customer c", "orders o", "item i", "product p"], "c.id = o.customer AND o.id = i.orders AND i.product = p.id AND c.id = 77"),
        ("one customer by name, 3 tables", vec!["customer c", "orders o", "item i"], "c.id = o.customer AND o.id = i.orders AND c.cname = 'customer 99'"),
        ("one region, one product, 5 tables", vec!["region r", "customer c", "orders o", "item i", "product p"], "r.id = c.region AND c.id = o.customer AND o.id = i.orders AND i.product = p.id AND r.rname = 'region 3' AND p.pname = 'product 5'"),
        ("everything, 3 tables", vec!["customer c", "orders o", "item i"], "c.id = o.customer AND o.id = i.orders"),
    ] {
        let mut t = [vec![], vec![]];
        let mut want: Option<Vec<String>> = None;
        for o in orders(&tables) {
            let sql = format!("SELECT COUNT(*), SUM(i.qty), MIN(c.cname), MAX(o.day) FROM {} WHERE {cond}", o.join(", "));
            for (k, t) in t.iter_mut().enumerate() {
                let mut best = f64::MAX;
                for _ in 0..3 {
                    let i = Instant::now();
                    let r = if k == 0 { slop(&mut e, &sql) } else { lite(&c, &sql) };
                    best = best.min(i.elapsed().as_secs_f64());
                    assert_eq!(want.get_or_insert_with(|| r.clone()), &r, "{sql}");
                    if best > 1.0 { break }
                }
                t.push(best * 1e3);
            }
        }
        for t in &mut t { t.sort_by(f64::total_cmp) }
        println!("| {name} | {:.2} ms | {:.2} ms | {:.2} ms | {:.2} ms |", t[0][0], t[0].last().unwrap(), t[1][0], t[1].last().unwrap());
    }
}
fn main() { std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap().join().unwrap() }
