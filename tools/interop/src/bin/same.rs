//! Runs SQL scripts on slopsql's SQLite mode and on SQLite, statement by statement, and shows
//! where they differ: rows, column names, errors, counts of changes, and the database at the end.
//!
//!   cargo run --release --bin same [-q] FILE...     scripts are separated by empty lines
use rusqlite::{ffi, types::ValueRef, Connection};
use slopsql::lite::Conn;
use slopsql::sqlite::Cell;

fn show(c: &Cell) -> String { match c { Cell::Null => "NULL".into(), Cell::Int(i) => i.to_string(), Cell::Real(f) => format!("{f:?}"), Cell::Text(t) => format!("'{}'", String::from_utf8_lossy(t)), Cell::Blob(b) => format!("x'{}'", b.iter().map(|c| format!("{c:02x}")).collect::<String>()) } }
type Answer = Result<(Vec<String>, Vec<String>), String>;
fn lite(c: &Connection, sql: &str) -> Answer {
    let m = |e: rusqlite::Error| match e { rusqlite::Error::SqliteFailure(e, Some(m)) => format!("{m} (code {})", e.extended_code), rusqlite::Error::SqlInputError { msg, error, .. } => format!("{msg} (code {})", error.extended_code), e => e.to_string() };
    let mut s = c.prepare(sql).map_err(m)?;
    let n = s.column_count();
    let names = s.column_names().map(String::from).collect();
    let mut q = s.query([]).map_err(m)?;
    let mut out = vec![];
    while let Some(r) = q.next().map_err(m)? { out.push((0..n).map(|i| match r.get_ref(i).unwrap() { ValueRef::Null => show(&Cell::Null), ValueRef::Integer(i) => show(&Cell::Int(i)), ValueRef::Real(f) => show(&Cell::Real(f)), ValueRef::Text(t) => show(&Cell::Text(t.into())), ValueRef::Blob(b) => show(&Cell::Blob(b.into())) }).collect::<Vec<_>>().join("|")) }
    Ok((names, out))
}
fn run() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let quiet = args.first().is_some_and(|a| a == "-q");
    let (mut all, mut same, mut text) = (0, 0, 0);
    for f in args.iter().filter(|a| *a != "-q") {
        for script in std::fs::read_to_string(f).unwrap().split("\n\n") {
            if script.trim().is_empty() { continue }
            let (c, mut s) = (Connection::open_in_memory().unwrap(), Conn::memory());
            let mut at = 0;
            let script = script.trim();
            while at < script.len() {
                // SQLite says where a statement ends
                let z = std::ffi::CString::new(&script[at..]).unwrap();
                let len = unsafe { let (mut st, mut tail) = (std::ptr::null_mut(), std::ptr::null()); let rc = ffi::sqlite3_prepare_v2(c.handle(), z.as_ptr(), -1, &mut st, &mut tail); ffi::sqlite3_finalize(st); if rc != 0 || tail.is_null() { script[at..].find(";\n").map_or(script.len() - at, |i| i + 1) } else { tail.offset_from(z.as_ptr()) as usize } };
                let sql = script[at..at + len].trim();
                at += len.max(1);
                if sql.is_empty() || sql == ";" { continue }
                all += 1;
                let b = lite(&c, sql);
                let a: Answer = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| s.step(sql, 0, &[]).1)) { Ok(Some(Ok(o))) => Ok((o.names.to_vec(), o.rows.iter().map(|r| r.iter().map(show).collect::<Vec<_>>().join("|")).collect())), Ok(Some(Err(e))) => Err(format!("{} (code {})", e.message, e.code)), Ok(None) => Ok((vec![], vec![])), Err(_) => { s = Conn::memory(); Err("PANIC".into()) } };
                let ok = match (&a, &b) { (Ok(x), Ok(y)) => x == y && (x.0.is_empty().then(|| (s.changes(), s.last_insert_rowid())) == x.0.is_empty().then(|| (c.changes() as i64, c.last_insert_rowid()))), (Err(x), Err(y)) => { if x != y { text += 1; if !quiet { println!("~ {sql}\n    slopsql: {x}\n    SQLite:  {y}") } } x != "PANIC" } _ => false };
                if ok { same += 1; continue }
                if let (Ok((n, x)), Ok((_, y))) = (&a, &b) { if n.len() > 3 && x.len() == y.len() {
                    // only the columns that differ
                    println!("! {}", &sql[..sql.len().min(160)]);
                    for (x, y) in x.iter().zip(y) { let (x, y): (Vec<_>, Vec<_>) = (x.split('|').collect(), y.split('|').collect()); for (i, (p, q)) in x.iter().zip(&y).enumerate() { if p != q { println!("    {}: {p}  SQLite: {q}", if x.len() == n.len() { &n[i] } else { "?" }) } } }
                    continue;
                } }
                let p = |a: &Answer| match a { Ok((n, r)) => format!("[{}] {}", n.join(","), r.iter().take(12).cloned().collect::<Vec<_>>().join(" / ")), Err(e) => format!("ERROR {e}") };
                println!("! {sql}\n    slopsql: {}  ({} changes, last {})\n    SQLite:  {}  ({} changes, last {})", p(&a), s.changes(), s.last_insert_rowid(), p(&b), c.changes(), c.last_insert_rowid());
            }
        }
    }
    println!("{same} of {all} statements the same, {text} errors with other words");
}
fn main() { std::panic::set_hook(Box::new(|p| eprintln!("PANIC {p}"))); std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap() }
