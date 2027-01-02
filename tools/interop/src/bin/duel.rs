//! Random databases, queries and changes, run by slopsql's SQLite mode and by SQLite.
//!
//!   cargo run --release --bin duel ROUNDS [SEED] [file]
//!
//! With `file`, both work on one database file, statement by statement taking turns, next to a
//! copy that only SQLite touches; what they leave must be the same, and pass integrity_check.
use rusqlite::{types::ValueRef, Connection};
use slopsql::{lite::Conn, sqlite::Cell};
use std::fmt::Write;

struct R(u64);
impl R {
    fn n(&mut self, n: u64) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0.wrapping_mul(0x9e3779b97f4a7c15) >> 20) % n.max(1) }
    fn p(&mut self, percent: u64) -> bool { self.n(100) < percent }
    fn of<'a>(&mut self, v: &[&'a str]) -> &'a str { v[self.n(v.len() as u64) as usize] }
}
fn show(c: &Cell) -> String { match c { Cell::Null => "NULL".into(), Cell::Int(i) => i.to_string(), Cell::Real(f) => format!("{:?}", f + 0.0), Cell::Text(t) => format!("'{}'", String::from_utf8_lossy(t)), Cell::Blob(b) => format!("x{b:02x?}") } }
type Answer = Result<Vec<String>, String>;
fn lite(c: &Connection, sql: &str) -> Answer {
    let m = |e: rusqlite::Error| match e { rusqlite::Error::SqliteFailure(_, Some(m)) => m, rusqlite::Error::SqlInputError { msg, .. } => msg, e => e.to_string() };
    let mut s = c.prepare(sql).map_err(m)?;
    let n = s.column_count();
    let mut q = s.query([]).map_err(m)?;
    let mut out = vec![];
    while let Some(r) = q.next().map_err(m)? { out.push((0..n).map(|i| match r.get_ref(i).unwrap() { ValueRef::Null => show(&Cell::Null), ValueRef::Integer(i) => show(&Cell::Int(i)), ValueRef::Real(f) => show(&Cell::Real(f)), ValueRef::Text(t) => show(&Cell::Text(t.into())), ValueRef::Blob(b) => show(&Cell::Blob(b.into())) }).collect::<Vec<_>>().join("|")) }
    Ok(out)
}
fn slop(c: &mut Conn, sql: &str) -> Answer {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| c.query(sql, &[]))) { Ok(Ok(o)) => Ok(o.rows.iter().map(|r| r.iter().map(show).collect::<Vec<_>>().join("|")).collect()), Ok(Err(e)) => Err(e.message.clone()), Err(_) => Err("PANIC".into()) }
}

struct T { name: String, cols: Vec<String>, rowid: bool }
struct G { r: R, ts: Vec<T>, scope: Vec<(String, Vec<String>)>, deep: u32, made: u32 }
impl G {
    fn lit(&mut self) -> String {
        match self.r.n(20) { 0..=8 => (self.r.n(12) as i64 - 2).to_string(), 9 => "NULL".into(), 10 => format!("{}.5", self.r.n(6)), 11 => format!("{}.0", self.r.n(6)), 12..=14 => format!("'{}'", self.r.of(&["a", "b", "A", "ab", "B", "abc", "", "b "])), 15 => format!("'{}'", self.r.n(12)), 16 => self.r.of(&["x'61'", "x''", "x'0062'"]).into(), 17 => self.r.of(&[if self.scope.is_empty() { "77" } else { "9223372036854775807" }, "-9223372036854775807", "1e300", "'1.0'", "' 3 '", "'3x'", "2147483648"]).into(), 18 => self.r.n(400).to_string(), _ => "'2024-02-29'".into() }
    }
    fn col(&mut self) -> String {
        if self.scope.is_empty() { return self.lit() }
        let n = self.scope.len() as u64;
        let (t, c) = &self.scope[self.r.n(n) as usize].clone();
        let c = &c[self.r.n(c.len() as u64) as usize];
        format!("{t}.{c}")
    }
    fn expr(&mut self, d: u32) -> String {
        if d == 0 || self.r.p(25) { return if self.r.p(70) { self.col() } else { self.lit() } }
        let d = d - 1;
        match self.r.n(24) {
            0..=3 => { let o = self.r.of(&["+", "-", "*", "/", "%", "||", "&", "|", "<<", ">>"]); format!("({} {o} {})", self.expr(d), self.expr(d)) }
            4..=8 => self.cond(d),
            9 => format!("(-{})", self.expr(d)),
            10 => format!("(~{})", self.expr(d)),
            11 => { let t = self.r.of(&["INTEGER", "TEXT", "REAL", "NUMERIC", "BLOB"]); format!("CAST({} AS {t})", self.expr(d)) }
            12 => { let e = if self.r.p(50) { format!(" ELSE {}", self.expr(d)) } else { String::new() }; format!("CASE WHEN {} THEN {}{e} END", self.cond(d), self.expr(d)) }
            13 => format!("CASE {} WHEN {} THEN {} WHEN {} THEN {} END", self.expr(d), self.expr(d), self.expr(d), self.expr(d), self.expr(d)),
            14 => { let f = self.r.of(&["abs", "length", "upper", "lower", "typeof", "hex", "quote", "trim", "round", "unicode", "sign", "ltrim", "octet_length", "ltrim"]); let x = self.expr(d); if f == "zeroblob" { "zeroblob(3)".into() } else if matches!(f, "abs") { format!("abs(({x}) % 1000)") } else { format!("{f}({x})") } }
            15 => { let f = self.r.of(&["coalesce", "ifnull", "nullif", "max", "min", "instr", "substr", "iif", "replace"]); let (a, b) = (self.expr(d), self.expr(d)); match f { "iif" | "replace" => format!("{f}({a}, {b}, {})", self.expr(d)), _ => format!("{f}({a}, {b})") } }
            16 if self.deep < 2 => { let q = self.sub(1, true); format!("({q})") }
            17 => format!("({} COLLATE {})", self.expr(d), self.r.of(&["NOCASE", "BINARY", "RTRIM"])),
            _ => if self.r.p(80) { self.col() } else { self.lit() },
        }
    }
    fn cond(&mut self, d: u32) -> String {
        let e = d.saturating_sub(1);
        match self.r.n(18) {
            0..=6 => { let o = self.r.of(&["=", "<", "<=", ">", ">=", "<>", "=", "IS", "IS NOT"]); let (a, b) = (if self.r.p(70) { self.col() } else { self.expr(e) }, if self.r.p(60) { self.lit() } else { self.expr(e) }); format!("({a} {o} {b})") }
            7 => format!("({} AND {})", self.cond(e), self.cond(e)),
            8 => format!("({} OR {})", self.cond(e), self.cond(e)),
            9 => format!("(NOT {})", self.cond(e)),
            10 => format!("({} {}BETWEEN {} AND {})", self.col(), if self.r.p(20) { "NOT " } else { "" }, self.lit(), self.lit()),
            11 | 12 => { let n = self.r.n(4); let v: Vec<String> = (0..n).map(|_| if self.r.p(90) { self.lit() } else { self.expr(e) }).collect(); format!("({} {}IN ({}))", self.col(), if self.r.p(25) { "NOT " } else { "" }, v.join(", ")) }
            13 if self.deep < 2 => { let c = self.col(); let q = self.sub(1, false); format!("({c} {}IN ({q}))", if self.r.p(25) { "NOT " } else { "" }) }
            14 if self.deep < 2 => { let q = self.sub(1, false); format!("({}EXISTS ({q}))", if self.r.p(25) { "NOT " } else { "" }) }
            15 => format!("({} IS {}NULL)", self.col(), if self.r.p(50) { "NOT " } else { "" }),
            16 => format!("({} {} '{}')", self.col(), self.r.of(&["LIKE", "NOT LIKE", "GLOB"]), self.r.of(&["a%", "%b", "_", "a*", "[a-b]*", "A%", "1%"])),
            _ => if self.scope.len() > 0 && self.r.p(50) { let (a, b) = (self.col(), self.col()); format!("(({a}, {b}) {} ({}, {}))", self.r.of(&["=", "<", ">=", "<>"]), self.lit(), self.lit()) } else { self.col() },
        }
    }
    fn from(&mut self, joins: u64) -> String {
        let mut s = String::new();
        let n = 1 + self.r.n(joins);
        for i in 0..n {
            self.made += 1;
            let a = format!("t{}", self.made);
            let (src, cols) = if self.deep < 2 && self.r.p(15) {
                let keep = std::mem::take(&mut self.scope);
                let k = 1 + self.r.n(3) as usize;
                let q = self.sub(k, false);
                self.scope = keep;
                let cols: Vec<String> = (0..k).map(|i| format!("c{i}")).collect();
                self.made += 1;
                (format!("({q})"), cols)
            } else { let i = self.r.n(self.ts.len() as u64) as usize; let t = &self.ts[i]; let mut c = t.cols.clone(); if t.rowid { c.push("rowid".into()) } (t.name.clone(), c) };
            let join = if i == 0 { "" } else { self.r.of(&[", ", " JOIN ", " LEFT JOIN ", " JOIN ", " LEFT JOIN ", " CROSS JOIN ", " RIGHT JOIN ", " FULL JOIN "]) };
            self.scope.push((a.clone(), cols));
            write!(s, "{join}{src} AS {a}").unwrap();
            if i > 0 && join != ", " {
                if self.r.p(75) { let c = self.scope.last().unwrap().clone(); let x = &c.1[self.r.n(c.1.len() as u64) as usize]; let last = self.scope.pop().unwrap(); let y = self.col(); self.scope.push(last); write!(s, " ON {a}.{x} = {y}").unwrap(); if self.r.p(25) { write!(s, " AND {}", self.cond(1)).unwrap() } } else { write!(s, " ON {}", self.cond(1)).unwrap() }
            }
        }
        s
    }
    /// A query inside another, with `n` columns c0, c1...; `one` if it gives one row at most.
    fn sub(&mut self, n: usize, one: bool) -> String {
        self.deep += 1;
        let mark = self.scope.len();
        let f = self.from(2);
        let w = if self.r.p(60) { format!(" WHERE {}", self.cond(2)) } else { String::new() };
        let out = if one || self.r.p(20) { (0..n).map(|i| { let g = self.agg(); format!("{g} AS c{i}") }).collect::<Vec<_>>().join(", ") } else { (0..n).map(|i| { let e = self.expr(1); format!("{e} AS c{i}") }).collect::<Vec<_>>().join(", ") };
        let d = if self.r.p(15) { "DISTINCT " } else { "" };
        self.scope.truncate(mark);
        self.deep -= 1;
        format!("SELECT {d}{out} FROM {f}{w}")
    }
    fn agg(&mut self) -> String {
        let mut x = self.expr(1);
        // an aggregate of outer columns only would belong to the outer query, and leave it with
        // columns from no row in particular
        if self.deep > 0 { let (t, c) = self.scope.last().unwrap(); x = format!("ifnull({x}, {t}.{})", c[0]) }
        let d = if self.r.p(20) { "DISTINCT " } else { "" };
        let f = match self.r.n(8) { 0 | 1 => "count(*)".to_string(), 2 => format!("count({d}{x})"), 3 => format!("min({x})"), 4 => format!("max({x})"), 5 => format!("sum({d}typeof({x}) = 'text')"), 6 => format!("total(length({x}))"), _ => format!("avg({d}length({x}))") };
        if self.r.p(15) { let mut c = self.cond(1); if self.deep > 0 { let (t, k) = self.scope.last().unwrap(); c = format!("({t}.{} IS 77 OR {c})", k[0]) } format!("{f} FILTER (WHERE {c})") } else { f }
    }
    fn core(&mut self, n: usize) -> String {
        let mark = self.scope.len();
        let f = self.from(3);
        let w = if self.r.p(70) { format!(" WHERE {}", self.cond(3)) } else { String::new() };
        let s = if self.r.p(30) {
            let k = self.r.n(3) as usize;
            let keys: Vec<String> = (0..k).map(|_| if self.r.p(70) { self.col() } else { self.expr(1) }).collect();
            let out: Vec<String> = (0..n).map(|i| if i < k { keys[i].clone() } else { self.agg() }).collect();
            let g = if k > 0 { format!(" GROUP BY {}", keys.join(", ")) } else { String::new() };
            let h = if k > 0 && self.r.p(30) { let a = self.agg(); format!(" HAVING {a} > {}", self.r.n(3)) } else { String::new() };
            format!("SELECT {} FROM {f}{w}{g}{h}", out.join(", "))
        } else {
            let mut out: Vec<String> = (0..n).map(|_| self.expr(2)).collect();
            if self.r.p(12) { let (a, b) = (self.col(), self.expr(1)); let part = if self.r.p(50) { format!("PARTITION BY {} ", self.col()) } else { String::new() }; let all = self.scope[mark..].iter().flat_map(|(t, c)| c.iter().map(move |c| format!("{t}.{c}"))).collect::<Vec<_>>().join(", "); let f = match self.r.n(8) { 0 => "row_number()".to_string(), 1 => "rank()".into(), 2 => format!("lag({b}, {})", self.r.n(3)), 3 => format!("first_value({b})"), 4 => format!("max({b})"), 5 => format!("count({b})"), 6 => "ntile(3)".into(), _ => format!("sum(length({b}))") }; let frame = if self.r.p(40) { self.r.of(&[" ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING", " ROWS 2 PRECEDING", " GROUPS BETWEEN 1 PRECEDING AND CURRENT ROW", " ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING EXCLUDE CURRENT ROW", " RANGE UNBOUNDED PRECEDING"]) } else { "" }; let k = out.len() - 1; out[k] = format!("{f} OVER ({part}ORDER BY {a}, {all}{frame})"); }
            let d = if self.r.p(15) { "DISTINCT " } else { "" };
            format!("SELECT {d}{} FROM {f}{w}", out.join(", "))
        };
        self.scope.truncate(mark);
        s
    }
    fn query(&mut self) -> (String, bool) {
        self.made = 0;
        let n = 1 + self.r.n(4) as usize;
        let mut s = self.core(n);
        if self.r.p(15) { for _ in 0..1 + self.r.n(2) { let o = self.r.of(&["UNION", "UNION ALL", "INTERSECT", "EXCEPT"]); let c = self.core(n); write!(s, " {o} {c}").unwrap() } }
        let sorted = self.r.p(50);
        if sorted { write!(s, " ORDER BY {}", (1..=n).map(|i| format!("{i}{}", self.r.of(&["", " DESC", " ASC NULLS LAST", "", " DESC NULLS FIRST"]))).collect::<Vec<_>>().join(", ")).unwrap(); if self.r.p(30) { write!(s, " LIMIT {}", self.r.n(8)).unwrap(); if self.r.p(40) { write!(s, " OFFSET {}", self.r.n(5)).unwrap() } } }
        (s, sorted)
    }
    fn table(&mut self, k: usize) -> Vec<String> {
        let name = format!("x{k}");
        let n = 2 + self.r.n(4) as usize;
        let cols: Vec<String> = (0..n).map(|i| format!("{}{k}", (b'a' + i as u8) as char)).collect();
        let without = self.r.p(20);
        let ipk = !without && self.r.p(40);
        let mut d: Vec<String> = cols.iter().enumerate().map(|(i, c)| {
            if i == 0 && ipk { return format!("{c} INTEGER PRIMARY KEY") }
            let mut s = format!("{c} {}", self.r.of(&["INT", "TEXT", "REAL", "", "NUMERIC", "BLOB", "INTEGER", "VARCHAR(5)"]));
            if self.r.p(12) { s += " COLLATE NOCASE" }
            if self.r.p(10) { s += " UNIQUE" }
            if self.r.p(15) { write!(s, " DEFAULT {}", self.r.of(&["7", "'d'", "(1+1)", "-1.5"])).unwrap() }
            if self.r.p(8) { s += " NOT NULL" }
            if self.r.p(6) { write!(s, " CHECK (length({c}) < 4)").unwrap() }
            s
        }).collect();
        if without { d.push(format!("PRIMARY KEY ({}{})", cols[0], if self.r.p(50) { format!(", {}{}", cols[1], self.r.of(&["", " DESC"])) } else { String::new() })) }
        if self.r.p(12) { let c = cols[self.r.n(n as u64) as usize].clone(); d.insert(n, format!("g{k} AS (ifnull({c}, 0) || 'g'){}", self.r.of(&["", " STORED"]))); }
        let mut v = vec![format!("CREATE TABLE {name} ({}){}", d.join(", "), if without { " WITHOUT ROWID" } else { "" })];
        for i in 0..self.r.n(4) {
            let ks: Vec<String> = (0..1 + self.r.n(3)).map(|_| { let c = cols[self.r.n(n as u64) as usize].clone(); match self.r.n(12) { 0 => format!("length({c})"), 1 => format!("{c} COLLATE NOCASE"), 2 | 3 => format!("{c} DESC"), _ => c } }).collect();
            let w = if self.r.p(15) { format!(" WHERE {} {}", cols[self.r.n(n as u64) as usize], self.r.of(&["IS NOT NULL", "> 2", "= 'a'"])) } else { String::new() };
            v.push(format!("CREATE {}INDEX i{k}_{i} ON {name} ({}){w}", if self.r.p(10) { "UNIQUE " } else { "" }, ks.join(", ")));
        }
        if self.r.p(10) { v.push(format!("CREATE TRIGGER r{k} AFTER {} ON {name} BEGIN INSERT INTO log VALUES ('{name}', {}.{}); END", self.r.of(&["INSERT", "UPDATE"]), "new", cols[1])) }
        self.ts.push(T { name, cols, rowid: !without });
        v
    }
    fn change(&mut self) -> String {
        self.made = 0;
        let k = self.r.n(self.ts.len() as u64) as usize;
        let (name, cols, rowid) = (self.ts[k].name.clone(), self.ts[k].cols.clone(), self.ts[k].rowid);
        let or = if self.r.p(40) { self.r.of(&["OR IGNORE ", "OR REPLACE ", "OR FAIL ", "OR ABORT "]) } else { "" };
        match self.r.n(10) {
            0..=4 => {
                let m = 1 + self.r.n(cols.len() as u64) as usize;
                let rows: Vec<String> = (0..1 + self.r.n(6)).map(|_| format!("({})", (0..m).map(|_| self.lit()).collect::<Vec<_>>().join(", "))).collect();
                let up = if or.is_empty() && self.r.p(25) { if self.r.p(40) { " ON CONFLICT DO NOTHING".into() } else { let c = &cols[self.r.n(cols.len() as u64) as usize]; format!(" ON CONFLICT DO UPDATE SET {c} = {}", self.r.of(&[&format!("excluded.{c}"), "5", "'u'", &format!("{c} + 1")])) } } else { String::new() };
                format!("INSERT {or}INTO {name} ({}) VALUES {}{up}", cols[..m].join(", "), rows.join(", "))
            }
            5 => { let m = cols.len(); let q = self.core(m).replace(" COLLATE NOCASE", "").replace(" COLLATE RTRIM", ""); format!("INSERT OR IGNORE INTO {name} ({}) {q} ORDER BY {} LIMIT 20", cols.join(", "), (1..=m).map(|i| i.to_string()).collect::<Vec<_>>().join(", ")) }
            6 | 7 => { self.scope.push((name.clone(), cols.clone())); let n = 1 + self.r.n(2); let set: Vec<String> = (0..n).map(|_| { let c = cols[self.r.n(cols.len() as u64) as usize].clone(); let e = self.expr(2); format!("{c} = {e}") }).collect(); let w = self.cond(2); self.scope.clear(); let or = if or.contains("FAIL") || or.contains("REPLACE") || or.contains("IGNORE") { "" } else { or }; format!("UPDATE {or}{name} SET {} WHERE {w}", set.join(", ")) }
            _ => { self.scope.push((name.clone(), cols.clone())); let w = self.cond(2); self.scope.clear(); if rowid && self.r.p(20) { format!("DELETE FROM {name} WHERE rowid IN (SELECT rowid FROM {name} WHERE {w} ORDER BY rowid LIMIT 3)") } else { format!("DELETE FROM {name} WHERE {w}") } }
        }
    }
}

fn run() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let num = |i: usize, d: u64| a.get(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let (rounds, seed, shared) = (num(0, 200), num(1, 1), a.iter().any(|x| x == "file"));
    let dir = std::env::temp_dir().join(format!("duel{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (mut asked, mut wrong, mut errors, mut shown) = (0u64, 0, 0u64, 0);
    let (mut ties, mut slow, now) = (0u64, 0, std::env::var("DUEL_NOW"));
    for round in 0..rounds {
        let mut g = G { r: R((seed * 1_000_003 + round) * 7919 + 1), ts: vec![], scope: vec![], deep: 0, made: 0 };
        for _ in 0..4 { g.r.n(2); }
        let file = dir.join("a.db");
        for s in ["", "-journal", "-wal", "-shm"] { let _ = std::fs::remove_file(format!("{}{s}", file.display())); }
        let c = Connection::open_in_memory().unwrap();
        let mut log: Vec<String> = vec![];
        let (mut s, other) = if shared { let o = Connection::open(&file).unwrap(); o.execute_batch(&format!("PRAGMA page_size={}; PRAGMA auto_vacuum={};", g.r.of(&["512", "1024", "4096"]), g.r.n(3))).unwrap(); (Conn::open(&file).unwrap_or_else(|e| panic!("{}", e.message)), Some(o)) } else { (Conn::memory(), None) };
        let mut plan = vec!["CREATE TABLE log (t, v)".to_string()];
        let n = 1 + g.r.n(3) as usize;
        for k in 0..n { plan.extend(g.table(k)) }
        for _ in 0..4 + g.r.n(8) { let x = g.change(); plan.push(x) }
        let setup = plan.len();
        let (mut in_tx, mut owner) = (false, false);
        let mut bad = false;
        let mut i = 0;
        while !bad && i < setup + 30 {
            let (sql, sorted) = if i < setup { (plan[i].clone(), true) } else if g.r.p(70) { g.query() } else if g.r.p(15) { (if in_tx { g.r.of(&["COMMIT", "ROLLBACK"]) } else { "BEGIN" }.to_string(), true) } else { (g.change(), true) };
            i += 1;
            if !in_tx { owner = shared && g.r.p(40) }
            // for when one never ends
            if let Ok(f) = &now { std::fs::write(f, format!("{}{sql};\n", log.iter().map(|l| format!("{l};\n")).collect::<String>())).unwrap() }
            let t = std::time::Instant::now();
            let b = lite(&c, &sql);
            let theirs = t.elapsed();
            let x = match (&other, owner) { (Some(o), true) => lite(o, &sql), _ => slop(&mut s, &sql) };
            let ours = t.elapsed() - theirs;
            if ours.as_millis() > 300 && ours > theirs * 20 { println!("-- slow: {} ms, SQLite {:.1} ms\n{}{sql};\n", ours.as_millis(), theirs.as_secs_f64() * 1e3, if slow < 3 { log.iter().map(|l| format!("{l};\n")).collect::<String>() } else { String::new() }); slow += 1 }
            match sql.as_str() { "BEGIN" => in_tx = true, "COMMIT" | "ROLLBACK" => in_tx = false, _ => {} }
            asked += 1;
            if b.is_err() { errors += 1 }
            let order = |v: &Vec<String>| { let mut v = v.clone(); if !sorted { v.sort() } v };
            let ok = match (&x, &b) { (Ok(x), Ok(y)) => order(x) == order(y), (Err(x), Err(_)) => x != "PANIC", _ => false };
            // equal keys may come in any order
            let ok = ok || match (&x, &b) { (Ok(x), Ok(y)) if sql.contains(" LIMIT ") => alike(x) == alike(y), (Ok(x), Ok(y)) => { let (mut x, mut y) = (x.clone(), y.clone()); x.sort(); y.sort(); let t = x == y || (["DISTINCT", "GROUP", "UNION", "INTERSECT", "EXCEPT"].iter().any(|w| sql.contains(w)) && alike(&x) == alike(&y)); ties += t as u64; t } _ => false };
            let change = !sql.starts_with("SELECT");
            let mut why = format!("slopsql{}: {}\nSQLite: {}", if owner { " (SQLite on the shared file)" } else { "" }, both(&x, &b).0, both(&x, &b).1);
            let mut ok = ok;
            if change && ok {
                // every table through the engine that did not just write
                for (t, id) in g.ts.iter().map(|t| (t.name.as_str(), t.rowid)).chain([("log", false)]) {
                    let q = format!("SELECT {}* FROM {t}", if id { "rowid, " } else { "" });
                    let (x, y) = (match (&other, in_tx == owner) { (Some(o), true) => lite(o, &q), _ => slop(&mut s, &q) }, lite(&c, &q));
                    let (mut p, mut q) = (x.clone().unwrap_or_default(), y.clone().unwrap_or_default());
                    p.sort(); q.sort();
                    if p != q || x.is_ok() != y.is_ok() { ok = false; why = format!("table {t} after it\nslopsql: {}\nSQLite: {}", both(&x, &y).0, both(&x, &y).1); break }
                }
                if ok && !in_tx && g.r.p(25) { let v = if let Some(o) = &other { lite(o, "PRAGMA integrity_check") } else { slop(&mut s, "PRAGMA integrity_check") }; if v.as_ref().is_ok_and(|v| v != &["'ok'"]) || v.is_err() { ok = false; why = format!("integrity: {v:?}") } }
                log.push(sql.clone());
            }
            if !ok {
                bad = true;
                wrong += 1;
                shown += 1;
                if shown <= 12 { println!("-- round {round} of seed {seed}"); for l in &log { println!("{l};") } println!("{sql};\n{why}\n") }
            }
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!("{rounds} databases, {asked} statements ({errors} refused by SQLite, {ties} with equal rows in another order): {wrong} databases with a difference");
    if wrong > 0 { std::process::exit(1) }
}
/// Rows with what compares equal written alike: of 1 and 1.0, or 'a' and 'A', either may stand for both.
fn alike(v: &[String]) -> Vec<String> { let mut v: Vec<String> = v.iter().map(|r| r.split('|').map(|c| c.strip_suffix(".0").unwrap_or(c).to_lowercase()).collect::<Vec<_>>().join("|")).collect(); v.sort(); v }
fn both(a: &Answer, b: &Answer) -> (String, String) {
    let (Ok(x), Ok(y)) = (a, b) else { return (brief(a), brief(b)) };
    let only = |x: &Vec<String>, y: &Vec<String>| { let mut y = y.clone(); let v: Vec<String> = x.iter().filter(|r| match y.iter().position(|s| s == *r) { Some(i) => { y.swap_remove(i); false } None => true }).cloned().collect(); format!("{} rows, only here: {}", x.len(), v.iter().take(8).cloned().collect::<Vec<_>>().join(" / ")) };
    (only(x, y), only(y, x))
}
fn brief(a: &Answer) -> String { match a { Ok(r) => format!("{} rows: {}", r.len(), r.iter().take(10).cloned().collect::<Vec<_>>().join(" / ")), Err(e) => format!("ERROR {e}") } }
fn main() { std::panic::set_hook(Box::new(|p| eprintln!("PANIC {p}"))); std::thread::Builder::new().stack_size(1 << 29).spawn(run).unwrap().join().unwrap() }
