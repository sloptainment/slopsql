use slopsql::{check_script, grammar, host, lex::Host, line_col, parse_as, Context, Dialect, Error};
use std::io::Read;

const USAGE: &str = "\
slopsql: SQL:2023 (ISO/IEC 9075:2023) parser and validator that also takes PostgreSQL syntax

  slopsql check [--strict] [--as CONTEXT] [FILE...]   validate (stdin if no FILE)
  slopsql tree [--strict] [--full] [--as CONTEXT] [FILE]   print the syntax tree

--strict  SQL:2023 only, no PostgreSQL syntax
CONTEXT: direct (default) | prepared | module   (all but direct are always strict)
         ada | c | cobol | fortran | mumps | pascal | pli | java   (host programs)
         '<nonterminal>'   any ISO nonterminal, e.g. '<query expression>'
Exit status: 0 valid, 1 invalid, 2 usage or I/O error.";

fn die(m: &str) -> ! { eprintln!("{m}"); std::process::exit(2) }

fn main() {
    let mut a = std::env::args().skip(1);
    let cmd = a.next().unwrap_or_default();
    if cmd != "check" && cmd != "tree" { die(USAGE) }
    let (mut mode, mut full, mut files, mut dialect) = ("direct".to_string(), false, vec![], Dialect::Slop);
    while let Some(x) = a.next() {
        match x.as_str() {
            "--as" => mode = a.next().unwrap_or_else(|| die(USAGE)),
            "--strict" => dialect = Dialect::Ansi,
            "--full" => full = true,
            f if f.starts_with("--") => die(USAGE),
            f => files.push(f.to_string()),
        }
    }
    if files.is_empty() { files.push("-".into()) }
    let mut bad = false;
    for f in files {
        let mut b = vec![];
        let r = if f == "-" { std::io::stdin().read_to_end(&mut b).map(|_| ()) } else { std::fs::read(&f).map(|x| b = x) };
        if let Err(e) = r { die(&format!("{f}: {e}")) }
        let sql = String::from_utf8(b).unwrap_or_else(|_| die(&format!("{f}: not UTF-8")));
        let sql = sql.strip_prefix('\u{feff}').unwrap_or(&sql);
        let host = match mode.as_str() {
            "ada" => Some(Host::Ada), "c" => Some(Host::C), "cobol" => Some(Host::Cobol), "fortran" => Some(Host::Fortran),
            "mumps" => Some(Host::Mumps), "pascal" => Some(Host::Pascal), "pli" => Some(Host::Pli), "java" => Some(Host::Java), _ => None,
        };
        let (n, errs): (usize, Vec<Error>) = if let Some(h) = host {
            if cmd == "tree" { die("tree: not available for host programs") }
            host::check_program(sql, h)
        } else if mode == "direct" {
            let (st, e) = check_script(sql, dialect);
            if cmd == "tree" { for s in &st { print!("{}", s.tree.dump(sql, full)) } }
            (st.len(), e)
        } else {
            let (start, c) = match mode.as_str() {
                "prepared" => (Context::Prepared.start().to_string(), Context::Prepared),
                "module" => (Context::Module.start().to_string(), Context::Module),
                m if m.starts_with('<') && m.ends_with('>') => (m[1..m.len() - 1].to_string(), Context::Any),
                _ => die(USAGE),
            };
            if !grammar::token().ids.contains_key(&start) { die(&format!("no such nonterminal <{start}>")) }
            match parse_as(sql, &start, c) {
                Ok(t) => { if cmd == "tree" { print!("{}", t.dump(sql, full)) } (1, vec![]) }
                Err(e) => (0, e),
            }
        };
        for e in &errs {
            let (l, c) = line_col(sql, e.pos);
            eprintln!("{f}:{l}:{c}: {}: {}", if e.rule { "rule" } else { "syntax" }, e.message);
        }
        bad |= !errs.is_empty();
        if cmd == "check" { println!("{f}: {n} valid, {} error{}", errs.len(), if errs.len() == 1 { "" } else { "s" }) }
    }
    std::process::exit(bad as i32)
}
