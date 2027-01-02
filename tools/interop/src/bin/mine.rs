//! Runs a file of SQL in slopsql's SQLite mode and prints the last answer.
fn main() { let mut c = slopsql::lite::Conn::memory(); for l in std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap().split(";\n") { match c.query(l, &[]) { Ok(o) if o.is_query => for r in o.rows { println!("{r:?}") }, Err(e) => println!("ERR {}", e.message), _ => {} } } }
