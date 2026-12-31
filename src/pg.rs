//! PostgreSQL syntax: a port of scan.l and base_yylex, and an LR driver over tables that
//! build.rs generates from the unmodified gram.y.
//!
//! Syntax only. Checks that PostgreSQL makes in gram.y's C actions ("not yet implemented",
//! "multiple ORDER BY clauses", ...) are not reproduced.
use crate::earley::{Kind, Node, Tree};
use std::collections::HashMap;
use std::sync::OnceLock;

mod tables { include!(concat!(env!("OUT_DIR"), "/pg.rs")); }
use tables::*;

pub fn name(sym: u16) -> &'static str { SYMS[sym as usize] }

pub struct Fail { pub pos: usize, pub message: String }

fn sym(n: &str) -> u16 {
    static M: OnceLock<HashMap<&'static str, u16>> = OnceLock::new();
    M.get_or_init(|| SYMS.iter().enumerate().map(|(i, s)| (*s, i as u16)).collect())[n]
}
fn keyword(w: &str) -> Option<u16> {
    KEYWORDS.binary_search_by(|k| k.0.cmp(w)).ok().map(|i| KEYWORDS[i].1)
}

/// Words PostgreSQL does not allow as a column or table name.
pub fn is_reserved(w: &str) -> bool {
    let w = w.to_ascii_lowercase();
    KEYWORDS.binary_search_by(|k| k.0.cmp(&w)).is_ok_and(|i| KEYWORDS[i].3)
}

#[derive(Clone, Copy)]
struct Tok { sym: u16, start: usize, end: usize }

fn space(c: u8) -> bool { matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0c | 0x0b) }
fn start(c: u8) -> bool { c.is_ascii_alphabetic() || c == b'_' || c >= 0x80 }
fn cont(c: u8) -> bool { start(c) || c.is_ascii_digit() || c == b'$' }
fn opc(c: u8) -> bool { b"~!@#^&|`?+-*/%<>=".contains(&c) }

/// White space and comments. `None`: unterminated comment.
fn skip(b: &[u8], mut p: usize) -> Option<usize> {
    loop {
        if b.get(p).is_some_and(|c| space(*c)) { p += 1 }
        else if b[p..].starts_with(b"--") { while p < b.len() && b[p] != b'\n' && b[p] != b'\r' { p += 1 } }
        else if b[p..].starts_with(b"/*") {
            let mut d = 1;
            p += 2;
            while d > 0 {
                if p + 1 >= b.len() { return None }
                match &b[p..p + 2] { b"/*" => { d += 1; p += 2 } b"*/" => { d -= 1; p += 2 } _ => p += 1 }
            }
        } else { return Some(p) }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Quote { Plain, Escaped, /** B'' and X'': no doubled quotes */ Bits }

/// From an opening quote at `p` to past the closing one, following 'a'<newline>'b' continuation.
fn quoted(b: &[u8], mut p: usize, kind: Quote) -> Option<usize> {
    loop {
        p += 1;
        loop {
            match *b.get(p)? {
                b'\\' if kind == Quote::Escaped => p += 2,
                b'\'' if kind != Quote::Bits && b.get(p + 1) == Some(&b'\'') => p += 2,
                b'\'' => break,
                _ => p += 1,
            }
        }
        p += 1;
        // only white space and -- comments, with at least one newline, may intervene
        let (mut n, mut nl) = (p, false);
        loop {
            if b.get(n).is_some_and(|c| space(*c)) { nl |= matches!(b[n], b'\n' | b'\r'); n += 1 }
            else if b[n..].starts_with(b"--") { while n < b.len() && b[n] != b'\n' && b[n] != b'\r' { n += 1 } }
            else { break }
        }
        if !nl || b.get(n) != Some(&b'\'') { return Some(p) }
        p = n;
    }
}

fn digits(b: &[u8], mut p: usize, lead: bool, ok: fn(u8) -> bool) -> Option<usize> {
    let at = |p: usize| b.get(p).is_some_and(|c| ok(*c));
    if lead && b.get(p) == Some(&b'_') { p += 1 }
    if !at(p) { return None }
    loop { if at(p) { p += 1 } else if b.get(p) == Some(&b'_') && at(p + 1) { p += 2 } else { return Some(p) } }
}

fn number(b: &[u8], p: usize) -> Result<(u16, usize), &'static str> {
    let dec = |p| digits(b, p, false, |c| c.is_ascii_digit());
    let junk = |e: usize| if b.get(e).is_some_and(|c| start(*c)) { Err("trailing junk after numeric literal") } else { Ok(e) };
    if b[p] == b'0' {
        let r: Option<(fn(u8) -> bool, _)> = match b.get(p + 1) {
            Some(b'x' | b'X') => Some((|c| c.is_ascii_hexdigit(), "invalid hexadecimal integer")),
            Some(b'o' | b'O') => Some((|c| (b'0'..=b'7').contains(&c), "invalid octal integer")),
            Some(b'b' | b'B') => Some((|c| c == b'0' || c == b'1', "invalid binary integer")),
            _ => None,
        };
        if let Some((f, m)) = r { return Ok((sym("ICONST"), junk(digits(b, p + 2, true, f).ok_or(m)?)?)) }
    }
    let int = dec(p);
    let mut e = int.unwrap_or(p);
    let mut real = int.is_none();
    if b.get(e) == Some(&b'.') && !(int.is_some() && b.get(e + 1) == Some(&b'.')) { e = dec(e + 1).unwrap_or(e + 1); real = true }
    if matches!(b.get(e), Some(b'e' | b'E')) {
        let s = e + 1 + matches!(b.get(e + 1), Some(b'+' | b'-')) as usize;
        match dec(s) { Some(x) => { e = x; real = true } None => return Err("trailing junk after numeric literal") }
    }
    junk(e)?;
    let fits = !real && std::str::from_utf8(&b[p..e]).unwrap().replace('_', "").parse::<i32>().is_ok();
    Ok((sym(if fits { "ICONST" } else { "FCONST" }), e))
}

fn lex(s: &str, from: usize) -> Result<Tok, Fail> {
    let b = s.as_bytes();
    let fail = |pos, m: &str| Err(Fail { pos, message: m.into() });
    let Some(p) = skip(b, from) else {
        let at = from + s[from..].find("/*").unwrap_or(0);
        return fail(at, "unterminated comment");
    };
    let tok = |n: &str, end| Ok(Tok { sym: sym(n), start: p, end });
    let Some(&c) = b.get(p) else { return Ok(Tok { sym: 0, start: p, end: p }) };
    let n = b.get(p + 1).copied().unwrap_or(0);
    let string = |at, kind, name| match quoted(b, at, kind) { Some(e) => tok(name, e), None => fail(p, "unterminated quoted string") };
    let ident = |at: usize, name| {
        let mut e = at + 1;
        loop {
            match b.get(e) {
                None => return fail(p, "unterminated quoted identifier"),
                Some(b'"') if b.get(e + 1) == Some(&b'"') => e += 2,
                Some(b'"') => break,
                _ => e += 1,
            }
        }
        if e == at + 1 { return fail(p, "zero-length delimited identifier") }
        tok(name, e + 1)
    };
    match (c, n) {
        (b'\'', _) => return string(p, Quote::Plain, "SCONST"),
        (b'"', _) => return ident(p, "IDENT"),
        (b'e' | b'E', b'\'') => return string(p + 1, Quote::Escaped, "SCONST"),
        (b'b' | b'B', b'\'') => return string(p + 1, Quote::Bits, "BCONST"),
        (b'x' | b'X', b'\'') => return string(p + 1, Quote::Bits, "XCONST"),
        // N'x' reads as the type NCHAR followed by a string
        (b'n' | b'N', b'\'') => return tok("NCHAR", p + 1),
        (b'u' | b'U', b'&') if b.get(p + 2) == Some(&b'\'') => return string(p + 2, Quote::Plain, "USCONST"),
        (b'u' | b'U', b'&') if b.get(p + 2) == Some(&b'"') => return ident(p + 2, "UIDENT"),
        _ => {}
    }
    if start(c) {
        let e = p + b[p..].iter().position(|c| !cont(*c)).unwrap_or(b.len() - p);
        let id = keyword(&s[p..e].to_ascii_lowercase()).unwrap_or_else(|| sym("IDENT"));
        return Ok(Tok { sym: id, start: p, end: e });
    }
    if c.is_ascii_digit() || (c == b'.' && n.is_ascii_digit()) {
        return match number(b, p) { Ok((t, e)) => Ok(Tok { sym: t, start: p, end: e }), Err(m) => fail(p, m) };
    }
    if c == b'$' {
        if n.is_ascii_digit() {
            let e = p + 1 + b[p + 1..].iter().position(|c| !c.is_ascii_digit()).unwrap_or(b.len() - p - 1);
            if b.get(e).is_some_and(|c| start(*c)) { return fail(p, "trailing junk after parameter") }
            return tok("PARAM", e);
        }
        let mut e = p + 1;
        if b.get(e).is_some_and(|c| start(*c)) { while b.get(e).is_some_and(|c| cont(*c) && *c != b'$') { e += 1 } }
        if b.get(e) == Some(&b'$') {
            let tag = &s[p..=e];
            return match s[e + 1..].find(tag) { Some(i) => tok("SCONST", e + 1 + i + tag.len()), None => fail(p, "unterminated dollar-quoted string") };
        }
        return fail(p, "unexpected `$`");
    }
    match (c, n) { (b':', b':') => return tok("TYPECAST", p + 2), (b':', b'=') => return tok("COLON_EQUALS", p + 2), (b'.', b'.') => return tok("DOT_DOT", p + 2), _ => {} }
    if opc(c) {
        let mut e = p + b[p..].iter().position(|c| !opc(*c)).unwrap_or(b.len() - p);
        for m in ["/*", "--"] { if let Some(i) = s[p..e].find(m).filter(|i| *i > 0) { e = p + i } }
        // SQL compatibility: an operator may end in + or - only if it has a character that
        // no standard operator uses
        if !b[p..e].iter().any(|c| b"~!@#^&|`?%".contains(c)) { while e > p + 1 && matches!(b[e - 1], b'+' | b'-') { e -= 1 } }
        let n = match &s[p..e] { "=>" => "EQUALS_GREATER", ">=" => "GREATER_EQUALS", "<=" => "LESS_EQUALS", "<>" | "!=" => "NOT_EQUALS", _ => "" };
        if !n.is_empty() { return tok(n, e) }
        if e - p > 1 || !b"+-*/%^<>=".contains(&c) { return tok("Op", e) }
    }
    if b",()[].;:+-*/%^<>=".contains(&c) { return tok(&format!("'{}'", c as char), p + 1) }
    fail(p, &format!("unexpected `{}`", s[p..].chars().next().unwrap()))
}

/// base_yylex: one token of lookahead makes the grammar LALR(1).
fn next(s: &str, p: usize) -> Result<Tok, Fail> {
    let mut t = lex(s, p)?;
    let is = |t: &Tok, n: &[&str]| n.iter().any(|n| t.sym == sym(n));
    if is(&t, &["UIDENT", "USCONST"]) {
        let u = lex(s, t.end);
        t.sym = sym(if is(&t, &["UIDENT"]) { "IDENT" } else { "SCONST" });
        if let Ok(u) = u.as_ref().filter_kw("UESCAPE") {
            let q = lex(s, u.end)?;
            let v = &s[q.start..q.end];
            let ok = v.len() == 3 && v.starts_with('\'') && !matches!(v.as_bytes()[1], b'+' | b'\'' | b'"') && !v.as_bytes()[1].is_ascii_hexdigit() && !space(v.as_bytes()[1]);
            if !ok { return Err(Fail { pos: q.start, message: "invalid Unicode escape character".into() }) }
            t.end = q.end;
        }
        return Ok(t);
    }
    let (to, after): (_, &[&str]) = match name(t.sym) {
        "FORMAT" => ("FORMAT_LA", &["JSON"]),
        "NOT" => ("NOT_LA", &["BETWEEN", "IN_P", "LIKE", "ILIKE", "SIMILAR"]),
        "NULLS_P" => ("NULLS_LA", &["FIRST_P", "LAST_P"]),
        "WITH" => ("WITH_LA", &["TIME", "ORDINALITY"]),
        "WITHOUT" => ("WITHOUT_LA", &["TIME"]),
        _ => return Ok(t),
    };
    if lex(s, t.end).is_ok_and(|n| is(&n, after)) { t.sym = sym(to) }
    Ok(t)
}
trait FilterKw<'a> { fn filter_kw(self, k: &str) -> Result<&'a Tok, ()>; }
impl<'a> FilterKw<'a> for Result<&'a Tok, &'a Fail> {
    fn filter_kw(self, k: &str) -> Result<&'a Tok, ()> { self.ok().filter(|t| t.sym == sym(k)).ok_or(()) }
}

/// End of an E'...' or $tag$...$tag$ string.
pub fn string(s: &str, p: usize) -> Option<usize> {
    lex(s, p).ok().filter(|t| t.start == p && t.sym == sym("SCONST")).map(|t| t.end)
}

// ---- LR driver ----

fn find(at: &[u32], v: &[(u16, u16)], st: u16, x: u16) -> Option<u16> {
    let r = &v[at[st as usize] as usize..at[st as usize + 1] as usize];
    r.binary_search_by_key(&x, |a| a.0).ok().map(|i| r[i].1)
}
fn action(st: u16, x: u16) -> u16 { find(ACTIONS_AT, ACTIONS, st, x).unwrap_or(DEFAULT[st as usize]) }
fn goto(st: u16, x: u16) -> u16 { find(GOTOS_AT, GOTOS, st, x).unwrap() }

/// Would `x` be shifted (or, for end of input, accepted) from here?
fn viable(stack: &[u16], x: u16) -> bool {
    // a private copy of only the part of the stack that reductions touch
    let mut base = stack.len();
    let mut top: Vec<u16> = vec![];
    loop {
        let a = action(*top.last().unwrap_or(&stack[base - 1]), x);
        if a == ERR { return false }
        if a & 1 == 1 { return true }
        let (l, n) = RULES[(a >> 1) as usize];
        if a >> 1 == 0 { return x == 0 }
        for _ in 0..n { if top.pop().is_none() { base -= 1 } }
        let s = goto(*top.last().unwrap_or(&stack[base - 1]), l);
        top.push(s);
    }
}

fn show(t: u16) -> String {
    match name(t) {
        "IDENT" => "an identifier".into(),
        "SCONST" => "a string".into(),
        "ICONST" | "FCONST" => "a number".into(),
        "Op" => "an operator".into(),
        "TYPECAST" => "::".into(),
        "$end" | "UIDENT" | "USCONST" | "BCONST" | "XCONST" | "PARAM" | "DOT_DOT" | "COLON_EQUALS" | "EQUALS_GREATER" => String::new(),
        "LESS_EQUALS" => "<=".into(), "GREATER_EQUALS" => ">=".into(), "NOT_EQUALS" => "<>".into(),
        n if n.starts_with('\'') => n.trim_matches('\'').into(),
        n if n.starts_with("MODE_") => String::new(),
        n => n.trim_end_matches("_P").trim_end_matches("_LA").into(),
    }
}

/// Parses one statement starting at `from`, up to and including its `;` (or end of input).
pub fn statement(s: &str, from: usize) -> Result<Tree, Fail> {
    let mut stack = vec![0u16];
    let mut nodes: Vec<Node> = vec![];
    let mut vals: Vec<u32> = vec![];
    let mut p = from;
    loop {
        let t = next(s, p)?;
        let semi = t.sym == sym("';'");
        // a `;` ends the statement unless we are inside BEGIN ATOMIC ... END
        let x = if semi && viable(&stack, 0) { 0 } else { t.sym };
        loop {
            let a = action(*stack.last().unwrap(), x);
            if a == ERR {
                let mut e: Vec<String> = (1..TERMS).filter(|x| viable(&stack, *x)).map(|x| (x, show(x))).filter(|(_, n)| !n.is_empty()).map(|x| x.1).collect();
                if e.iter().any(|x| x == "an identifier") { e.retain(|n| !keyword(&n.to_ascii_lowercase()).is_some_and(|k| !KEYWORDS.iter().any(|w| w.1 == k && w.2))) }
                if viable(&stack, 0) { e.push(";".into()) }
                e.sort_by_key(|n| (n.starts_with("a ") || n.starts_with("an "), n.clone()));
                e.dedup();
                let more = e.len().saturating_sub(8);
                e.truncate(8);
                let found = if t.sym == 0 { "end of input".into() } else { format!("`{}`", &s[t.start..t.end]) };
                let more = if more > 0 { format!(" (+{more} more)") } else { String::new() };
                return Err(Fail { pos: t.start, message: format!("unexpected {found}; expected {}{more}", e.join(", ")) });
            }
            if a & 1 == 1 {
                stack.push(a >> 1);
                vals.push(nodes.len() as u32);
                nodes.push(Node { kind: Kind::Token, start: t.start, end: t.end, kids: vec![] });
                break;
            }
            if a >> 1 == 0 {
                let end = if semi { t.end } else { t.start };
                return Ok(renumber(nodes, vals[0], end));
            }
            let (l, n) = RULES[(a >> 1) as usize];
            let kids = vals.split_off(vals.len() - n as usize);
            stack.truncate(stack.len() - n as usize);
            // empty productions leave no trace in the tree
            let kids: Vec<u32> = kids.into_iter().filter(|k| nodes[*k as usize].kind == Kind::Token || !nodes[*k as usize].kids.is_empty()).collect();
            if let Some(bad) = action_check(s, &nodes, l, &kids) { return Err(bad) }
            let (a, b) = match (kids.first(), kids.last()) { (Some(a), Some(b)) => (nodes[*a as usize].start, nodes[*b as usize].end), _ => (t.start, t.start) };
            vals.push(nodes.len() as u32);
            nodes.push(Node { kind: Kind::Pg(l), start: a, end: b, kids });
            stack.push(goto(*stack.last().unwrap(), l));
        }
        p = t.end;
    }
}

/// The syntax errors that gram.y raises from C code: check_func_name, check_qualified_name
/// and check_indirection.
fn action_check(s: &str, nodes: &[Node], lhs: u16, kids: &[u32]) -> Option<Fail> {
    let [a, b] = kids else { return None };
    let (a, b) = (&nodes[*a as usize], &nodes[*b as usize]);
    match name(lhs) {
        "indirection" | "opt_indirection" if s[a.start..a.end].ends_with('*') =>
            Some(Fail { pos: a.end - 1, message: "improper use of `*`".into() }),
        "func_name" | "qualified_name" => {
            // names only: no `[...]` and no `.*`
            let mut n = b;
            loop {
                let el = &nodes[*n.kids.last()? as usize];
                let t = &s[el.start..el.end];
                if t.starts_with('[') || t.ends_with('*') { return Some(Fail { pos: el.start, message: format!("unexpected `{}` in a name", &t[..1]) }) }
                if n.kids.len() < 2 { return None }
                n = &nodes[n.kids[0] as usize];
            }
        }
        _ => None,
    }
}

/// Puts the root first, as `Tree` promises, dropping unreferenced nodes.
fn renumber(nodes: Vec<Node>, root: u32, end: usize) -> Tree {
    let mut out: Vec<Node> = vec![];
    let mut work = vec![(root, None::<u32>)];
    while let Some((n, parent)) = work.pop() {
        let id = out.len() as u32;
        let src = &nodes[n as usize];
        out.push(Node { kids: vec![], ..src.clone() });
        if let Some(p) = parent { out[p as usize].kids.push(id) }
        work.extend(src.kids.iter().rev().map(|k| (*k, Some(id))));
    }
    Tree { nodes: out, end }
}
