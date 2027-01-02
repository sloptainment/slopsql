use slopsql::{check_script, engine, grammar, lite, sqlite, lex, host, lex::Host, line_col, parse_as, Context, Dialect, Error};
use std::io::{IsTerminal, Read, Write};

const USAGE: &str = "\
slopsql: SQL:2023 (ISO/IEC 9075:2023) parser and validator that also takes PostgreSQL syntax

  slopsql check [--strict] [--as CONTEXT] [FILE...]   validate (stdin if no FILE)
  slopsql check --catalog [FILE...]   also check names and types against the script's own tables
  slopsql run [--db DATABASE] [FILE...]   execute (prompt if no FILE); --db keeps the data in a file
  slopsql run --sqlite [--db DATABASE] [FILE...]   SQLite's SQL and files; an existing SQLite file needs no --sqlite
  slopsql tree [--strict] [--full] [--as CONTEXT] [FILE]   print the syntax tree

--strict  SQL:2023 only, no PostgreSQL syntax
CONTEXT: direct (default) | prepared | module   (all but direct are always strict)
         ada | c | cobol | fortran | mumps | pascal | pli | java   (host programs)
         '<nonterminal>'   any ISO nonterminal, e.g. '<query expression>'
Exit status: 0 valid, 1 invalid, 2 usage or I/O error.";

fn die(m: &str) -> ! { eprintln!("{m}"); std::process::exit(2) }

fn main() {
    // deep expressions recurse; give them room
    let t = std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap();
    std::process::exit(t.join().unwrap_or(2))
}

fn read(f: &str) -> String {
    let mut b = vec![];
    let r = if f == "-" { std::io::stdin().read_to_end(&mut b).map(|_| ()) } else { std::fs::read(f).map(|x| b = x) };
    if let Err(e) = r { die(&format!("{f}: {e}")) }
    let s = String::from_utf8(b).unwrap_or_else(|_| die(&format!("{f}: not UTF-8")));
    s.strip_prefix('\u{feff}').map(str::to_string).unwrap_or(s)
}

fn report(f: &str, sql: &str, e: &engine::Error) {
    let (l, c) = line_col(sql, e.pos.unwrap_or(0));
    eprintln!("{f}:{l}:{c}: ERROR {}: {}", e.code, e.message);
}

enum Db { Own(engine::Engine), Lite(lite::Conn) }

/// Rows as a table, the same way for SQLite's values: numbers to the right.
fn table(o: &lite::Outcome) -> String {
    let show = |c: &sqlite::Cell| match c { sqlite::Cell::Null => String::new(), sqlite::Cell::Blob(b) => format!("x'{}'", b.iter().map(|b| format!("{b:02x}")).collect::<String>()), c => lite::value::string(c).replace('\n', "\\n") };
    let len = |s: &str| s.chars().count();
    let cells: Vec<Vec<String>> = o.rows.iter().map(|r| r.iter().map(show).collect()).collect();
    let w: Vec<usize> = o.names.iter().enumerate().map(|(i, n)| cells.iter().map(|r| len(&r[i])).max().unwrap_or(0).max(len(n))).collect();
    let mut out = String::new();
    let mut line = |v: Vec<String>, by: &str| { out += v.join(by).trim_end(); out.push('\n') };
    line(o.names.iter().zip(&w).map(|(c, w)| format!(" {c:^w$} ")).collect(), "|");
    line(w.iter().map(|w| "-".repeat(w + 2)).collect(), "+");
    for (r, x) in cells.iter().zip(&o.rows) { line(r.iter().zip(x.iter()).zip(&w).map(|((t, c), w)| if matches!(c, sqlite::Cell::Int(_) | sqlite::Cell::Real(_)) { format!(" {t:>w$} ") } else { format!(" {t:<w$} ") }).collect(), "|") }
    out + &format!("({} row{})\n", o.rows.len(), if o.rows.len() == 1 { "" } else { "s" })
}

/// Runs every complete statement in `sql`; returns how many failed.
fn execute(db: &mut Db, f: &str, sql: &str) -> usize {
    let db = match db {
        Db::Own(db) => db,
        Db::Lite(db) => {
            let (mut at, mut bad) = (0, 0);
            loop {
                let from = at + sql[at..].len() - sql[at..].trim_start().len();
                let before = db.total_changes();
                let (end, r) = db.step(sql, at, &[]);
                match r {
                    None => return bad,
                    Some(Ok(o)) if o.is_query => print!("{}", table(&o)),
                    Some(Ok(_)) => { let n = db.total_changes() - before; if n > 0 { println!("{n} row{} changed", if n == 1 { "" } else { "s" }) } else { println!("ok") } }
                    Some(Err(e)) => { bad += 1; let (l, c) = line_col(sql, from); eprintln!("{f}:{l}:{c}: ERROR: {}", e.message); }
                }
                at = end;
            }
        }
    };
    let (mut p, mut bad) = (0, 0);
    loop {
        p = lex::skip(sql, p, &Default::default()).0;
        if p >= sql.len() { return bad }
        let (end, r) = db.step(sql, p);
        match r {
            Ok(engine::Outcome::Rows { cols, rows }) => print!("{}", engine::format_table(&cols, &rows)),
            Ok(engine::Outcome::Done(t)) => println!("{t}"),
            Err(e) => { bad += 1; report(f, sql, &e) }
        }
        p = end;
    }
}

fn prompt(db: &mut Db, file: Option<&str>) -> i32 {
    let (mut buf, mut line) = (String::new(), String::new());
    let tty = std::io::stdin().is_terminal();
    if tty { println!("slopsql: {}. End statements with ; and quit with \\q", file.map_or("in memory, nothing is saved (use --db FILE to keep it)".into(), |f| format!("saving to {f}"))) }
    let mut bad = 0;
    loop {
        if tty { print!("{}", if buf.is_empty() { "slopsql> " } else { "      -> " }); let _ = std::io::stdout().flush(); }
        line.clear();
        if std::io::stdin().read_line(&mut line).unwrap_or(0) == 0 { bad += execute(db, "-", &buf); return (bad > 0) as i32 }
        if buf.is_empty() && matches!(line.trim(), "\\q" | "quit" | "exit") { return 0 }
        buf += &line;
        // a trigger has statements of its own inside
        let open = matches!(db, Db::Lite(_)) && { let w: Vec<String> = buf.split_whitespace().take(3).map(str::to_uppercase).collect(); w.first().is_some_and(|w| w == "CREATE") && w.iter().any(|w| w == "TRIGGER") && !buf.trim_end().trim_end_matches(';').trim_end().to_uppercase().ends_with("END") };
        if tty && !open && line.trim_end().ends_with(';') { execute(db, "-", &buf); buf.clear() }
        if buf.trim().is_empty() { buf.clear() }
    }
}

fn run() -> i32 {
    let mut a = std::env::args().skip(1);
    let cmd = a.next().unwrap_or_default();
    if cmd != "check" && cmd != "tree" && cmd != "run" { die(USAGE) }
    let (mut catalog, mut store, mut light) = (false, None, false);
    let (mut mode, mut full, mut files, mut dialect) = ("direct".to_string(), false, vec![], Dialect::Slop);
    while let Some(x) = a.next() {
        match x.as_str() {
            "--as" => mode = a.next().unwrap_or_else(|| die(USAGE)),
            "--db" if cmd == "run" => store = Some(a.next().unwrap_or_else(|| die(USAGE))),
            "--sqlite" if cmd == "run" => light = true,
            "--strict" => dialect = Dialect::Ansi,
            "--catalog" => catalog = true,
            "--full" => full = true,
            f if f.starts_with("--") => die(USAGE),
            f => files.push(f.to_string()),
        }
    }
    if cmd == "run" {
        // a SQLite file gets SQLite's rules, and a new one is made only if asked for
        light |= store.as_ref().is_some_and(sqlite::File::is);
        let mut db = if light {
            Db::Lite(match &store { None => lite::Conn::memory(), Some(f) => lite::Conn::open(f).unwrap_or_else(|e| die(&format!("slopsql: {f}: {}", e.message))) })
        } else {
            let db = match &store { None => engine::Engine::new(), Some(f) => engine::Engine::open(f).unwrap_or_else(|e| die(&format!("slopsql: {}", e.message))) };
            if db.dropped > 0 { eprintln!("slopsql: the last commit was never finished; dropped {} bytes of it", db.dropped) }
            Db::Own(db)
        };
        let code = if files.is_empty() { prompt(&mut db, store.as_deref()) } else { (files.iter().map(|f| execute(&mut db, f, &read(f))).sum::<usize>() > 0) as i32 };
        if store.is_some() && match &db { Db::Own(db) => db.in_transaction(), Db::Lite(db) => db.in_transaction() } { eprintln!("slopsql: the open transaction was not committed, so it was not saved") }
        return code;
    }
    if files.is_empty() { files.push("-".into()) }
    let mut bad = false;
    for f in files {
        let sql = read(&f);
        let sql = sql.as_str();
        if catalog {
            let (n, skipped, errs) = engine::check(sql);
            for e in &errs { report(&f, sql, e) }
            bad |= !errs.is_empty();
            println!("{f}: {n} valid, {} error{}, {skipped} not checked (unsupported)", errs.len(), if errs.len() == 1 { "" } else { "s" });
            continue;
        }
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
    bad as i32
}
