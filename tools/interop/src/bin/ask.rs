//! Prints what SQLite answers to each line of standard input.
use rusqlite::{types::ValueRef, Connection};
fn main() {
    let c = Connection::open_in_memory().unwrap();
    for l in std::io::stdin().lines() {
        let l = l.unwrap();
        let r = (|| -> rusqlite::Result<String> {
            let mut s = c.prepare(&l)?; let n = s.column_count(); let names = s.column_names().collect::<Vec<_>>().join(","); let mut q = s.query([])?; let mut o = vec![];
            while let Some(r) = q.next()? { o.push((0..n).map(|i| match r.get_ref(i).unwrap() { ValueRef::Null => "NULL".into(), ValueRef::Integer(i) => i.to_string(), ValueRef::Real(f) => format!("r{f:?}"), ValueRef::Text(t) => format!("'{}'", String::from_utf8_lossy(t)), ValueRef::Blob(b) => format!("x{b:?}") }).collect::<Vec<String>>().join("|")) }
            Ok(format!("[{names}] {}", o.join(" / ")))
        })();
        println!("{l}\n   => {}", r.unwrap_or_else(|e| format!("ERR {e}")));
    }
}
