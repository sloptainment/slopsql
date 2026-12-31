//! Reads NUL-separated statements, prints one verdict per line. Used by tools/compare_pg.py.
//! With `--slop`, uses the full dialect instead of the PostgreSQL grammar alone.
use std::io::Read;
fn main() {
    let mut b = String::new();
    std::io::stdin().read_to_string(&mut b).unwrap();
    for s in b.split('\0') {
        let args: Vec<String> = std::env::args().collect();
        if args.len() > 1 {
            let d = if args[1] == "--slop" { slopsql::Dialect::Slop } else { slopsql::Dialect::Ansi };
            let e = slopsql::check_script(s, d).1;
            println!("{}", e.first().map_or("ok".into(), |e| format!("err {} {}", e.rule, e.message.replace('\n', " "))));
            continue;
        }
        let pg = match slopsql::pg::statement(s, 0) {
            Ok(t) if s[t.end..].trim().is_empty() => "ok".into(),
            Ok(t) => format!("partial {}", t.end),
            Err(e) => format!("err {} {}", e.pos, e.message.replace('\n', " ")),
        };
        println!("{pg}");
    }
}
