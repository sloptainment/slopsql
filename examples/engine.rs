//! Runs NUL-separated statements in one database; prints one line of JSON-ish text per result.
//! Used by tools/compare_results.py.
use slopsql::engine::{Engine, Outcome};
use std::io::Read;
fn main() {
    std::thread::Builder::new().stack_size(1 << 30).spawn(|| {
        let mut b = String::new();
        std::io::stdin().read_to_string(&mut b).unwrap();
        let mut db = Engine::new();
        for s in b.split('\0') {
            match db.step(s, 0).1 {
                Err(e) => println!("!{} {}", e.code, e.message.replace('\n', " ")),
                Ok(Outcome::Done(t)) => println!("={t}"),
                Ok(Outcome::Rows { cols, rows }) => println!("#{}", rows.iter().map(|r| r.iter().zip(cols.iter()).map(|(v, c)| if v.is_null() { "\\N".into() } else { v.show(c.1).replace('\n', "\\n") }).collect::<Vec<_>>().join("\t")).collect::<Vec<_>>().join("\x01")),
            }
        }
    }).unwrap().join().unwrap();
}
