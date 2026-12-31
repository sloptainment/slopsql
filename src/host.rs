//! Finds and checks the SQL embedded in a host-language program
//! (Ada, C, COBOL, Fortran, MUMPS, Pascal, PL/I per Part 2; Java/SQLJ per Part 10).
use crate::earley::{self, Stop};
use crate::lex::Host;
use crate::{grammar, rules, syntax_error, Context, Error};

fn skip_host(s: &str, p: usize, h: Host) -> Option<usize> {
    let r = &s[p..];
    let line = || Some(p + r.find('\n').unwrap_or(r.len()));
    let block = |open: &str, close: &str| r.starts_with(open).then(|| p + r[open.len()..].find(close).map_or(r.len(), |i| i + open.len() + close.len()));
    match h {
        Host::C | Host::Java => if r.starts_with("//") { return line() } else if let Some(e) = block("/*", "*/") { return Some(e) },
        Host::Pli => if let Some(e) = block("/*", "*/") { return Some(e) },
        Host::Pascal => if let Some(e) = block("(*", "*)").or_else(|| block("{", "}")) { return Some(e) },
        Host::Ada => if r.starts_with("--") { return line() },
        Host::Fortran => if r.starts_with('!') { return line() },
        Host::Mumps => if r.starts_with(';') { return line() },
        Host::Cobol => if r.starts_with("*>") { return line() },
        Host::Any => {}
    }
    let q = r.chars().next()?;
    // Ada attributes and C digit separators make a lone ' ambiguous: only treat it as a
    // string where the language does
    let quote = match h {
        Host::Ada | Host::Mumps => q == '"',
        _ => q == '"' || q == '\'',
    };
    if !quote { return None }
    let b = s.as_bytes();
    let mut i = p + 1;
    while i < b.len() && b[i] != q as u8 && b[i] != b'\n' {
        if b[i] == b'\\' && matches!(h, Host::C | Host::Java) { i += 1 }
        i += 1;
    }
    Some((i + 1).min(s.len()))
}

fn prefix_at(s: &str, p: usize, h: Host) -> bool {
    let word = |p: usize, w: &str| s.get(p..p + w.len()).is_some_and(|x| x.eq_ignore_ascii_case(w))
        && !s[p + w.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_');
    if s[..p].ends_with(|c: char| c.is_alphanumeric() || c == '_') { return false }
    match h {
        Host::Java => s[p..].starts_with("#sql") && word(p + 1, "sql"),
        Host::Mumps => s[p..].starts_with('&') && word(p + 1, "SQL"),
        _ => {
            if !word(p, "EXEC") { return false }
            let n = p + 4 + s[p + 4..].len() - s[p + 4..].trim_start().len();
            n > p + 4 && word(n, "SQL")
        }
    }
}

/// Returns (number of valid embedded fragments, errors).
pub fn check_program(s: &str, h: Host) -> (usize, Vec<Error>) {
    let g = grammar::token();
    let ctx = Context::Embedded(h).ctx();
    let (stmt, decl) = (g.ids["embedded SQL statement"], g.ids["embedded SQL declare section"]);
    let (mut p, mut ok, mut errs) = (0, 0, vec![]);
    while p < s.len() {
        if !prefix_at(s, p, h) {
            p = skip_host(s, p, h).unwrap_or_else(|| p + s[p..].chars().next().unwrap().len_utf8());
            continue;
        }
        let r = match earley::parse(g, decl, s, p, &ctx, Stop::Longest) {
            Ok(t) => Ok(t),
            Err(d) => earley::parse(g, stmt, s, p, &ctx, Stop::Longest).map_err(|e| if d.pos > e.pos { d } else { e }),
        };
        let r = r.and_then(|t| {
            // <SQL terminator> is fixed by the language
            let last = s[p..t.end].trim_end();
            let up = last.to_uppercase();
            let want = match h {
                Host::Cobol => up.ends_with("END-EXEC"),
                Host::Mumps => up.ends_with(')'),
                Host::Fortran => s[t.end..].trim_start_matches([' ', '\t', '\r']).starts_with('\n') || s[t.end..].trim().is_empty(),
                Host::Any => true,
                _ => up.ends_with(';'),
            };
            if want { Ok(t) } else {
                Err(earley::parse(g, stmt, s, p, &ctx, Stop::Full).err().unwrap_or(earley::Fail { pos: t.end, expected: vec![] }))
            }
        });
        match r {
            Ok(t) => {
                let e = rules::check(s, &t);
                ok += e.is_empty() as usize;
                errs.extend(e);
                p = t.end;
            }
            Err(f) => {
                errs.push(syntax_error(g, s, &f, &ctx));
                p = f.pos.max(p + 4);
                while !s.is_char_boundary(p) { p += 1 }
            }
        }
    }
    (ok, errs)
}
