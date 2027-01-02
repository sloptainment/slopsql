//! Runs SQLite's logic tests on slopsql and on SQLite, and counts where they agree.
//!
//!   cargo run --release --bin slt [ansi] FILE...     `ansi` for slopsql's own dialect
use rusqlite::{types::ValueRef, Connection};
use slopsql::engine::{Engine, Outcome, Value};
use slopsql::lite::Conn;
use slopsql::sqlite::Cell;
use std::collections::BTreeMap;

fn num(f: f64) -> String { format!("{f:.3}") }
fn lite(c: &Connection, sql: &str) -> Result<Vec<Vec<String>>, String> {
    let mut s = c.prepare(sql).map_err(|e| e.to_string())?;
    let n = s.column_count();
    let mut rows = s.query([]).map_err(|e| e.to_string())?;
    let mut out = vec![];
    while let Some(r) = rows.next().map_err(|e| e.to_string())? {
        out.push((0..n).map(|i| match r.get_ref(i).unwrap() { ValueRef::Null => "NULL".into(), ValueRef::Integer(i) => num(i as f64), ValueRef::Real(f) => num(f), ValueRef::Text(t) => String::from_utf8_lossy(t).into_owned(), ValueRef::Blob(b) => format!("{b:?}") }).collect());
    }
    Ok(out)
}
fn slop(e: &mut Engine, sql: &str) -> Result<Vec<Vec<String>>, String> {
    match e.step(sql, 0).1.map_err(|e| format!("{} {}", e.code, e.message))? {
        Outcome::Done(_) => Ok(vec![]),
        Outcome::Rows { cols, rows } => Ok(rows.iter().map(|r| r.iter().zip(cols.iter()).map(|(v, c)| match v { Value::Null => "NULL".into(), Value::Bool(b) => num(*b as u8 as f64), v if c.1.is_num() => num(v.f64()), v => v.show(c.1) }).collect()).collect()),
    }
}
fn mine(c: &mut Conn, sql: &str) -> Result<Vec<Vec<String>>, String> {
    let o = c.query(sql, &[]).map_err(|e| e.message.clone())?;
    Ok(o.rows.iter().map(|r| r.iter().map(|c| match c { Cell::Null => "NULL".into(), Cell::Int(i) => num(*i as f64), Cell::Real(f) => num(*f), Cell::Text(t) => String::from_utf8_lossy(t).into_owned(), Cell::Blob(b) => format!("{b:?}") }).collect()).collect())
}
fn run() {
    let ansi = std::env::args().nth(1).is_some_and(|a| a == "ansi");
    let (mut total, mut why): ([usize; 4], BTreeMap<String, (usize, String)>) = ([0; 4], BTreeMap::new());
    for f in std::env::args().skip(1 + ansi as usize) {
        let text = std::fs::read_to_string(&f).unwrap();
        let (c, mut e) = (Connection::open_in_memory().unwrap(), Engine::new());
        let mut m = Conn::memory();
        // same, refused, different answer, should have failed
        let mut n = [0usize; 4];
        for r in text.replace('\r', "").split("\n\n").take(4000) {
            let mut lines: Vec<&str> = r.lines().filter(|l| !l.starts_with('#')).collect();
            let mut skip = false;
            while let Some(l) = lines.first() {
                if l.starts_with("skipif") { skip |= l.contains("sqlite") } else if l.starts_with("onlyif") { skip |= !l.contains("sqlite") } else { break }
                lines.remove(0);
            }
            let Some(h) = lines.first().copied().filter(|h| !skip && (h.starts_with("statement") || h.starts_with("query"))) else { continue };
            let sql = lines[1..].iter().take_while(|l| **l != "----").copied().collect::<Vec<_>>().join("\n");
            let (mut a, mut b) = (if ansi { slop(&mut e, &sql) } else { mine(&mut m, &sql) }, lite(&c, &sql));
            if !h.contains(" nosort") { for v in [&mut a, &mut b].into_iter().flatten() { v.sort() } }
            let k = match (&a, &b) { (Ok(x), Ok(y)) => if x == y || h.starts_with("statement") { 0 } else { 2 }, (Err(_), Err(_)) => 0, (Err(_), Ok(_)) => 1, (Ok(_), Err(_)) => 3 };
            n[k] += 1;
            if k > 0 {
                let m = match (&a, k) { (Err(m), 1) => m.split('\'').next().unwrap().chars().take(70).collect(), (_, 2) => "different answer".to_string(), _ => "accepted what SQLite refuses".into() };
                why.entry(m).or_insert((0, sql.chars().take(160).collect())).0 += 1;
            }
        }
        println!("{:45} {:5} same {:5} refused {:5} different {:3} should fail", f.rsplit("test/").next().unwrap(), n[0], n[1], n[2], n[3]);
        for i in 0..4 { total[i] += n[i] }
    }
    println!("total: {total:?}, {:.1}% same", 100.0 * total[0] as f64 / total.iter().sum::<usize>() as f64);
    let mut w: Vec<_> = why.into_iter().collect();
    w.sort_by_key(|x| std::cmp::Reverse(x.1 .0));
    for (m, (n, sql)) in w.iter().take(14) { println!("{n:6} {m}\n         {}", sql.replace('\n', " ")) }
}
fn main() { std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap() }
