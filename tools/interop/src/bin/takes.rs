//! Which statements of a file do slopsql and SQLite take? Only whether they can be read counts.
use slopsql::lite::Conn;
fn main() {
    let (mut n, mut bad) = (0, 0);
    for f in std::env::args().skip(1) {
        for s in std::fs::read_to_string(f).unwrap().split(";\n").filter(|s| !s.trim().is_empty()) {
            n += 1;
            let syntax = |m: &str| m.contains("syntax error") || m.contains("incomplete input") || m.contains("unrecognized token");
            let a = Conn::memory().prepare(s).map(|_| ()).map_err(|e| e.message.clone());
            let a = match a { Ok(()) => Conn::memory().query(s, &[]).map(|_| ()).map_err(|e| e.message.clone()), e => e };
            let b = rusqlite::Connection::open_in_memory().unwrap().prepare(s).map(|_| ()).map_err(|e| match e { rusqlite::Error::SqliteFailure(_, Some(m)) => m, rusqlite::Error::SqlInputError { msg, .. } => msg, e => e.to_string() });
            let (x, y) = (!matches!(&a, Err(m) if syntax(m)), !matches!(&b, Err(m) if syntax(m)));
            if x != y { bad += 1; println!("{s};   {}", if x { format!("only SQLite refuses: {}", b.unwrap_err()) } else { format!("only slopsql refuses: {}", a.unwrap_err()) }) }
        }
    }
    println!("{n} statements, {bad} that only one takes");
}
