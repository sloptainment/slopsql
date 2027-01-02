use slopsql::lite::Conn;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut e = Conn::memory();
    let t = std::time::Instant::now();
    let q = |e: &mut Conn, s: &str| { e.query(s, &[]).unwrap_or_else(|e| panic!("{}", e.message)) };
    q(&mut e, "CREATE TABLE orders (id INTEGER PRIMARY KEY, customer INTEGER NOT NULL, day INTEGER NOT NULL, cents INTEGER NOT NULL, note VARCHAR(20))");
    q(&mut e, "INSERT INTO orders WITH RECURSIVE g (n) AS (VALUES (1) UNION ALL SELECT n + 1 FROM g WHERE n < 200000) SELECT n, (n % 100003 * 7919) % 10000 + 1, (n % 100003 * 31) % 3650, (n % 10007 * 104729) % 100000, 'note ' || (n % 1000) FROM g");
    eprintln!("load {:?}", t.elapsed());
    for s in &a[2..] { let t = std::time::Instant::now(); for _ in 0..a[1].parse().unwrap() { q(&mut e, s); } eprintln!("{:?} {s}", t.elapsed() / a[1].parse().unwrap()) }
}
