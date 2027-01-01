//! Hand-written scanners for what ISO's BNF leaves to prose ("See the Syntax Rules"),
//! plus literals, where no separators may appear between characters.
use crate::earley::{self, Ctx};
use crate::grammar::{self, Bits, Grammar, Level, Term};
use crate::unicode::{is_part, is_start};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Host { Ada, C, Cobol, Fortran, Mumps, Pascal, Pli, Java, Any }

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum JavaPiece { Id, Name, Type, Modifiers, Constant, Expr }

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Class {
    /// any identifier-shaped word, reserved or not
    Word,
    Ident, Delimited, UnicodeDelimited, SqlLanguageIdent,
    Str, NStr, UStr, BinStr,
    Number, ExactNumber, Integer, DecimalInteger, LobLength,
    /// contents parsed by the named production of the character-level grammar
    Chars(&'static str),
    JsonLiteral, JsonString, JsonNumber, JsonVariable, JsonKey,
    HostIdent(Host), HostLabel, PliLabelVar, CharRepr,
    Java(JavaPiece),
    /// `MED`, written solid with the routine name that follows
    MedPrefix,
    Space, Hexit,
    /// implementation-defined extension points: this implementation defines none
    Never(&'static str),
}

const CHAR_LEXED: &[&str] = &[
    "date string", "time string", "timestamp string", "interval string",
    "CLI routine name",
    "SQLSTATE class code", "SQLSTATE subclass code",
];
const TOKEN_CLASSES: &[(&str, Class)] = &[
    ("identifier body", Class::Word),
    ("regular identifier", Class::Ident),
    ("delimited identifier", Class::Delimited),
    ("Unicode delimited identifier", Class::UnicodeDelimited),
    ("SQL language identifier", Class::SqlLanguageIdent),
    ("character string literal", Class::Str),
    ("national character string literal", Class::NStr),
    ("Unicode character string literal", Class::UStr),
    ("binary string literal", Class::BinStr),
    ("unsigned numeric literal", Class::Number),
    ("exact numeric literal", Class::ExactNumber),
    ("unsigned integer", Class::Integer),
    ("unsigned decimal integer", Class::DecimalInteger),
    ("large object length token", Class::LobLength),
    ("JSON path literal", Class::JsonLiteral),
    ("JSON path string literal", Class::JsonString),
    ("JSON path numeric literal", Class::JsonNumber),
    ("JSON path named variable", Class::JsonVariable),
    ("JSON path key name", Class::JsonKey),
    ("JSON path identifier", Class::JsonKey),
    ("Ada host identifier", Class::HostIdent(Host::Ada)),
    ("C host identifier", Class::HostIdent(Host::C)),
    ("COBOL host identifier", Class::HostIdent(Host::Cobol)),
    ("Fortran host identifier", Class::HostIdent(Host::Fortran)),
    ("MUMPS host identifier", Class::HostIdent(Host::Mumps)),
    ("Pascal host identifier", Class::HostIdent(Host::Pascal)),
    ("PL/I host identifier", Class::HostIdent(Host::Pli)),
    ("host label identifier", Class::HostLabel),
    ("host PL/I label variable", Class::PliLabelVar),
    ("character representation", Class::CharRepr),
    ("CLI parameter name", Class::Ident),
    ("foreign-data wrapper parameter name", Class::Ident),
    ("server type", Class::Str),
    ("server version", Class::Str),
    ("foreign-data wrapper interface routine prefix", Class::MedPrefix),
    ("java id", Class::Java(JavaPiece::Id)),
    ("Java identifier", Class::Java(JavaPiece::Id)),
    ("simple variable", Class::Java(JavaPiece::Id)),
    ("java class name", Class::Java(JavaPiece::Name)),
    ("java datatype", Class::Java(JavaPiece::Type)),
    ("Java data type", Class::Java(JavaPiece::Type)),
    ("modifiers", Class::Java(JavaPiece::Modifiers)),
    ("java constant expression", Class::Java(JavaPiece::Constant)),
    ("Rval expression", Class::Java(JavaPiece::Expr)),
    ("Lval expression", Class::Java(JavaPiece::Expr)),
];
const NEVER: &[&str] = &[
    "direct implementation-defined statement", "preparable implementation-defined statement",
    "implementation-defined JSON representation option", "implementation-defined CLI generic name",
];
/// Whole host programs are handled by `host::check_program`, not by the token grammar.
const PROGRAMS: &[&str] = &[
    "embedded SQL Ada program", "embedded SQL C program", "embedded SQL COBOL program",
    "embedded SQL Fortran program", "embedded SQL MUMPS program", "embedded SQL Pascal program",
    "embedded SQL PL/I program", "embedded SQL Java program",
];

impl Class {
    pub fn of(name: &str, level: Level) -> Option<Class> {
        if let Some(n) = NEVER.iter().chain(PROGRAMS).find(|n| **n == name) { return Some(Class::Never(n)) }
        match level {
            Level::Token => TOKEN_CLASSES.iter().find(|c| c.0 == name).map(|c| c.1.clone())
                .or_else(|| CHAR_LEXED.iter().find(|n| **n == name).map(|n| Class::Chars(n))),
            Level::Char => match name {
                "space" => Some(Class::Space),
                "hexit" => Some(Class::Hexit),
                _ => None,
            },
        }
    }
    pub fn names(level: Level) -> Vec<&'static str> {
        match level {
            Level::Token => TOKEN_CLASSES.iter().map(|c| c.0).chain(CHAR_LEXED.iter().copied()).collect(),
            Level::Char => vec!["space", "hexit"],
        }
    }
    pub fn label(&self) -> String {
        match self {
            Class::Ident => "regular identifier".into(),
            Class::HostIdent(_) => "host identifier".into(),
            Class::Chars(n) | Class::Never(n) => n.to_string(),
            c => TOKEN_CLASSES.iter().find(|x| x.1 == *c).map_or(format!("{c:?}"), |x| x.0.into()),
        }
    }
}

// ---- separators ----

/// Skips <separator>. Bracketed comments nest. Returns (offset, saw a newline).
pub fn skip(s: &str, mut p: usize, ctx: &Ctx) -> (usize, bool) {
    let mut nl = false;
    loop {
        let r = &s[p..];
        let Some(c) = r.chars().next() else { return (p, nl) };
        if c.is_whitespace() {
            nl |= matches!(c, '\n' | '\r');
            p += c.len_utf8();
        } else if ctx.json {
            return (p, nl);
        } else if r.starts_with("--") || (ctx.host == Some(Host::Java) && r.starts_with("//")) {
            p += r.find('\n').unwrap_or(r.len());
            nl = true;
        } else if r.starts_with("/*") {
            match comment_end(s, p) { Some(e) => { nl |= s[p..e].contains('\n'); p = e } None => return (p, nl) }
        } else {
            return (p, nl);
        }
    }
}

pub fn comment_end(s: &str, p: usize) -> Option<usize> {
    let b = s.as_bytes();
    let (mut i, mut depth) = (p + 2, 1);
    while i + 1 < b.len() {
        match &b[i..i + 2] {
            b"/*" => { depth += 1; i += 2 }
            b"*/" => { depth -= 1; i += 2; if depth == 0 { return Some(i) } }
            _ => i += 1,
        }
    }
    None
}

/// From `p`: offset of the next `;` (or end), and of the last `[` or `??(` before it.
pub fn bracket_ahead(s: &str, mut p: usize, ctx: &Ctx) -> (usize, usize) {
    let mut last = 0;
    loop {
        p = skip(s, p, ctx).0;
        let Some(c) = s[p..].chars().next() else { return (s.len() + 1, last) };
        match c {
            ';' => return (p + 1, last),
            '[' => last = p + 1,
            '?' if s[p..].starts_with("??(") => last = p + 1,
            '\'' | '"' => { p = quoted(s, p, c as u8).unwrap_or(p + 1); continue }
            _ => {}
        }
        p += c.len_utf8();
    }
}

// ---- scanners: each returns the end offset ----

pub fn word_end(s: &str, p: usize) -> Option<usize> {
    let mut it = s[p..].char_indices();
    if !is_start(it.next()?.1) { return None }
    Some(it.find(|x| !is_part(x.1)).map_or(s.len(), |x| p + x.0))
}

/// `quote ... quote`, doubled quotes escape.
pub fn quoted(s: &str, p: usize, q: u8) -> Option<usize> {
    let b = s.as_bytes();
    if b.get(p) != Some(&q) { return None }
    let mut i = p + 1;
    loop {
        if *b.get(i)? == q {
            if b.get(i + 1) == Some(&q) { i += 2; continue }
            return Some(i + 1);
        }
        i += 1;
    }
}

/// A quoted string plus continuations: `'a' <newline> 'b'`.
fn string_run(s: &str, p: usize, ctx: &Ctx, ok: fn(&str) -> bool) -> Option<usize> {
    let mut e = quoted(s, p, b'\'')?;
    if !ok(&s[p + 1..e - 1]) { return None }
    loop {
        let (n, nl) = skip(s, e, ctx);
        if !nl { return Some(e) }
        match quoted(s, n, b'\'') {
            Some(x) if ok(&s[n + 1..x - 1]) => e = x,
            _ => return Some(e),
        }
    }
}

/// Optional `_charset` introducer.
fn introducer(s: &str, p: usize, ctx: &Ctx) -> usize {
    if s.as_bytes().get(p) != Some(&b'_') { return p }
    let one = |q: usize| word_end(s, q).or_else(|| quoted(s, q, b'"'));
    let Some(mut e) = one(p + 1) else { return p };
    while s.as_bytes().get(e) == Some(&b'.') {
        match one(e + 1) { Some(x) => e = x, None => break }
    }
    skip(s, e, ctx).0
}

fn uescape(s: &str, e: usize, ctx: &Ctx) -> usize {
    let n = skip(s, e, ctx).0;
    match word_end(s, n) {
        Some(w) if s[n..w].eq_ignore_ascii_case("UESCAPE") => quoted(s, skip(s, w, ctx).0, b'\'').unwrap_or(e),
        _ => e,
    }
}

fn prefixed(s: &str, p: usize, c: u8) -> bool { s.as_bytes().get(p).map(u8::to_ascii_uppercase) == Some(c) }

fn digits(s: &str, p: usize, ok: fn(u8) -> bool, lead_underscore: bool) -> Option<usize> {
    let b = s.as_bytes();
    let mut i = p;
    if lead_underscore && b.get(i) == Some(&b'_') { i += 1 }
    if !b.get(i).is_some_and(|c| ok(*c)) { return None }
    loop {
        if b.get(i).is_some_and(|c| ok(*c)) { i += 1 }
        else if b.get(i) == Some(&b'_') && b.get(i + 1).is_some_and(|c| ok(*c)) { i += 2 }
        else { return Some(i) }
    }
}
fn decimal(s: &str, p: usize) -> Option<usize> { digits(s, p, |c| c.is_ascii_digit(), false) }
fn integer(s: &str, p: usize) -> Option<usize> {
    if s.as_bytes().get(p) == Some(&b'0') {
        let f: Option<fn(u8) -> bool> = match s.as_bytes().get(p + 1).map(u8::to_ascii_uppercase) {
            Some(b'X') => Some(|c| c.is_ascii_hexdigit()),
            Some(b'O') => Some(|c| (b'0'..=b'7').contains(&c)),
            Some(b'B') => Some(|c| c == b'0' || c == b'1'),
            _ => None,
        };
        if let Some(f) = f { return digits(s, p + 2, f, true) }
    }
    decimal(s, p)
}
fn exact(s: &str, p: usize) -> Option<usize> {
    let b = s.as_bytes();
    if b.get(p) == Some(&b'.') { return decimal(s, p + 1) }
    let i = integer(s, p)?;
    // `1..2` is a <double period>, not `1.` followed by `.2`
    if decimal(s, p) == Some(i) && b.get(i) == Some(&b'.') && b.get(i + 1) != Some(&b'.') {
        return Some(decimal(s, i + 1).unwrap_or(i + 1));
    }
    Some(i)
}
fn number(s: &str, p: usize) -> Option<usize> {
    let e = exact(s, p)?;
    if prefixed(s, e, b'E') {
        let mut i = e + 1;
        if matches!(s.as_bytes().get(i), Some(b'+' | b'-')) { i += 1 }
        if let Some(x) = decimal(s, i) { return Some(x) }
    }
    Some(e)
}
/// Two <non-delimiter token>s need a separator between them.
fn bounded(s: &str, e: usize) -> Option<usize> {
    if s[e..].chars().next().is_some_and(is_part) { None } else { Some(e) }
}

fn json_string(s: &str, p: usize) -> Option<usize> {
    let b = s.as_bytes();
    if b.get(p) != Some(&b'"') { return None }
    let mut i = p + 1;
    loop {
        match *b.get(i)? {
            b'"' => return Some(i + 1),
            b'\n' | b'\r' => return None,
            b'\\' => match *b.get(i + 1)? {
                b'u' if b.get(i + 2) == Some(&b'{') => {
                    let n = b[i + 3..].iter().position(|c| *c == b'}')?;
                    u32::from_str_radix(s.get(i + 3..i + 3 + n)?, 16).ok().filter(|c| *c <= 0x10FFFF)?;
                    i += n + 4;
                }
                b'u' => { if !b.get(i + 2..i + 6)?.iter().all(u8::is_ascii_hexdigit) { return None } i += 6 }
                b'x' => { if !b.get(i + 2..i + 4)?.iter().all(u8::is_ascii_hexdigit) { return None } i += 4 }
                b'0'..=b'9' if b[i + 1] != b'0' => return None,
                _ => i += 1 + s[i + 1..].chars().next()?.len_utf8(),
            },
            _ => i += 1,
        }
    }
}
fn json_key(s: &str, p: usize) -> Option<usize> {
    let ok = |c: char, first: bool| c == '$' || c == '_' || if first { is_start(c) } else { is_part(c) };
    let mut it = s[p..].char_indices();
    if !ok(it.next()?.1, true) { return None }
    Some(it.find(|x| !ok(x.1, false)).map_or(s.len(), |x| p + x.0))
}
fn json_number(s: &str, p: usize) -> Option<usize> {
    let plain = |s: &str, p: usize| digits(s, p, |c| c.is_ascii_digit(), false).filter(|e| !s[p..*e].contains('_'));
    let b = s.as_bytes();
    let mut e = if b.get(p) == Some(&b'.') { plain(s, p + 1)? } else {
        let i = plain(s, p)?;
        if i > p + 1 && b[p] == b'0' { return None }
        if b.get(i) == Some(&b'.') && !s[i + 1..].starts_with(|c: char| c.is_alphabetic()) { plain(s, i + 1).unwrap_or(i + 1) } else { i }
    };
    if prefixed(s, e, b'E') {
        let i = e + 1 + matches!(b.get(e + 1), Some(b'+' | b'-')) as usize;
        e = plain(s, i)?;
    }
    if json_key(s, e).is_some() { None } else { Some(e) }
}

fn ident_with(s: &str, p: usize, extra: &str) -> Option<usize> {
    let mut it = s[p..].char_indices();
    let c = it.next()?.1;
    if !(c.is_ascii_alphabetic() || (c == '_' && extra.contains('_'))) { return None }
    Some(it.find(|(_, c)| !(c.is_ascii_alphanumeric() || extra.contains(*c))).map_or(s.len(), |x| p + x.0))
}
fn host_ident(s: &str, p: usize, h: Host) -> Option<usize> {
    match h {
        Host::Cobol => {
            // COBOL words may start with a digit but need a letter
            let e = p + s[p..].find(|c: char| !(c.is_ascii_alphanumeric() || c == '-')).unwrap_or(s.len() - p);
            let w = s[p..e].trim_end_matches('-');
            (w.bytes().any(|c| c.is_ascii_alphabetic()) && !w.starts_with('-')).then_some(p + w.len())
        }
        Host::Mumps => if s[p..].starts_with('%') { Some(ident_with(s, p + 1, "").unwrap_or(p + 1)) } else { ident_with(s, p, "") },
        Host::Pli => ident_with(s, p, "_$#@"),
        Host::Fortran => ident_with(s, p, "_").filter(|_| !s[p..].starts_with('_')),
        _ => ident_with(s, p, "_"),
    }
}

fn balanced(s: &str, p: usize, stop: &[u8]) -> Option<usize> {
    let b = s.as_bytes();
    let (mut i, mut d) = (p, 0);
    while i < b.len() {
        match b[i] {
            c if d == 0 && stop.contains(&c) => break,
            b'"' | b'\'' => {
                let q = b[i];
                i += 1;
                while *b.get(i)? != q { if b[i] == b'\\' { i += 1 } i += 1 }
            }
            b'(' | b'[' | b'{' => d += 1,
            b')' | b']' | b'}' => { if d == 0 { break } d -= 1 }
            b'#' if s[i..].starts_with("#sql") => return None,
            _ => {}
        }
        i += 1;
    }
    let e = p + s[p..i.min(s.len())].trim_end().len();
    (e > p).then_some(e)
}
fn java(s: &str, p: usize, j: JavaPiece) -> Option<usize> {
    let id = |p| ident_with(s, p, "_$");
    let dotted = |p| { let mut e = id(p)?; while s[e..].starts_with('.') { match id(e + 1) { Some(x) => e = x, None => break } } Some(e) };
    match j {
        JavaPiece::Id => id(p),
        JavaPiece::Name => dotted(p),
        JavaPiece::Type => { let mut e = dotted(p)?; while s[e..].starts_with("[]") { e += 2 } Some(e) }
        JavaPiece::Modifiers => {
            const M: &[&str] = &["public", "protected", "private", "static", "final", "abstract", "strictfp"];
            let (mut e, mut n) = (None, p);
            while let Some(w) = id(n) {
                if !M.contains(&&s[n..w]) { break }
                e = Some(w);
                n = w + (s.len() - w - s[w..].trim_start().len());
            }
            e
        }
        JavaPiece::Constant => balanced(s, p, b","),
        JavaPiece::Expr => balanced(s, p, b"="),
    }
}

/// An identifier in the slopsql dialect: PostgreSQL's reserved words stay reserved, and an
/// ANSI reserved word becomes usable unless it is written like one of ANSI's own functions.
fn slop_word(s: &str, p: usize) -> Option<usize> {
    let part = |c: char| c == '$' || is_part(c);
    let mut it = s[p..].char_indices();
    if !it.next().is_some_and(|(_, c)| c == '_' || is_start(c)) { return None }
    let e = it.find(|x| !part(x.1)).map_or(s.len(), |x| p + x.0);
    let w = s[p..e].to_uppercase();
    if crate::pg::is_reserved(&w) { return None }
    // INTERVAL '1' MONTH: a field name after a string is never an alias
    if matches!(w.as_str(), "YEAR" | "MONTH" | "DAY" | "HOUR" | "MINUTE" | "SECOND") && s[..p].trim_end().ends_with('\'') { return None }
    let g = grammar::token();
    if g.reserved.contains(&w) {
        let rest = &s[skip(s, e, &Ctx::default()).0..];
        if rest.starts_with('\'') || (rest.starts_with('(') && g.called.contains(&w)) { return None }
    }
    Some(e)
}

pub fn scan(c: &Class, s: &str, p: usize, ctx: &Ctx) -> Option<usize> {
    use Class::*;
    let b = s.as_bytes()[p];
    let path = matches!(c, JsonLiteral | JsonString | JsonNumber | JsonVariable | JsonKey);
    if ctx.json && !path && !matches!(c, Integer) { return None }
    if path && !ctx.json {
        // The simplified accessor (`doc.a[0].b`) reuses path productions in SQL text, where
        // SQL's own lexical rules apply: keys are identifiers, subscripts are numbers.
        return match c {
            JsonKey => scan(&Ident, s, p, ctx),
            JsonString => scan(&Delimited, s, p, ctx),
            JsonLiteral | JsonNumber => scan(&Number, s, p, ctx),
            _ => None,
        };
    }
    match c {
        Word => word_end(s, p),
        Ident if ctx.slop => slop_word(s, p),
        Ident => word_end(s, p).filter(|e| !grammar::token().reserved.contains(&s[p..*e].to_uppercase())),
        SqlLanguageIdent => word_end(s, p).filter(|e| s[p..*e].is_ascii() && !grammar::token().reserved.contains(&s[p..*e].to_uppercase())),
        Delimited => quoted(s, p, b'"').filter(|e| e - p > 2),
        UnicodeDelimited => {
            if !prefixed(s, p, b'U') || s.as_bytes().get(p + 1) != Some(&b'&') { return None }
            quoted(s, p + 2, b'"').filter(|e| e - p > 4).map(|e| uescape(s, e, ctx))
        }
        Str if ctx.slop && matches!(b, b'e' | b'E' | b'$') => crate::pg::string(s, p),
        Str => { if b != b'\'' && b != b'_' { return None } string_run(s, introducer(s, p, ctx), ctx, |_| true) }
        NStr => { if !prefixed(s, p, b'N') { return None } string_run(s, p + 1, ctx, |_| true) }
        UStr => {
            let q = introducer(s, p, ctx);
            if !prefixed(s, q, b'U') || s.as_bytes().get(q + 1) != Some(&b'&') { return None }
            string_run(s, q + 2, ctx, |_| true).map(|e| uescape(s, e, ctx))
        }
        BinStr => {
            if !prefixed(s, p, b'X') { return None }
            string_run(s, p + 1, ctx, |t| t.bytes().all(|c| c == b' ' || c.is_ascii_hexdigit()) && t.bytes().filter(|c| *c != b' ').count() % 2 == 0)
        }
        Number => number(s, p).and_then(|e| bounded(s, e)),
        ExactNumber => exact(s, p).and_then(|e| bounded(s, e)),
        Integer => integer(s, p).and_then(|e| bounded(s, e)),
        DecimalInteger => decimal(s, p).and_then(|e| bounded(s, e)),
        LobLength => {
            let e = p + s.as_bytes()[p..].iter().take_while(|c| c.is_ascii_digit()).count();
            let m = s.as_bytes().get(e)?.to_ascii_uppercase();
            if e > p && b"KMGTP".contains(&m) { bounded(s, e + 1) } else { None }
        }
        Chars(n) => {
            if n.ends_with("string") && b != b'\'' { return None }
            if !n.ends_with("string") && !b.is_ascii_alphanumeric() { return None }
            let g = grammar::chars();
            let end = if b == b'\'' { quoted(s, p, b'\'')? } else { p + s[p..].find(|c: char| !is_part(c)).unwrap_or(s.len() - p) };
            earley::recognize_chars(g, g.ids[*n], &s[p..end]).then_some(end)
        }
        JsonString => json_string(s, p),
        JsonNumber => json_number(s, p),
        JsonLiteral => json_string(s, p).or_else(|| json_number(s, p)).or_else(|| {
            json_key(s, p).filter(|e| matches!(&s[p..*e], "null" | "true" | "false"))
        }),
        JsonVariable => if b == b'$' { json_key(s, p).filter(|e| *e > p + 1) } else { None },
        JsonKey => json_key(s, p),
        HostIdent(h) => match ctx.host { Some(x) if x == *h || x == Host::Any => host_ident(s, p, *h), _ => None },
        HostLabel => ctx.host.and_then(|_| ident_with(s, p, "_-")),
        PliLabelVar => match ctx.host { Some(Host::Pli | Host::Any) => host_ident(s, p, Host::Pli), _ => None },
        CharRepr => match ctx.host {
            Some(_) if b == b'\'' => (s.as_bytes().get(p + 1) == Some(&b'\'')).then_some(p + 2),
            Some(_) => Some(p + s[p..].chars().next()?.len_utf8()),
            None => None,
        },
        Java(j) => match ctx.host {
            Some(Host::Java | Host::Any) => java(s, p, *j),
            // <Java identifier> also appears inside SQL/JRT literals, checked elsewhere
            _ => None,
        },
        MedPrefix => (s[p..].starts_with("MED") && (s.len() == p + 3 || s[p + 3..].starts_with(|c: char| c.is_ascii_uppercase()))).then_some(p + 3),
        Space => (b == b' ').then_some(p + 1),
        Hexit => b.is_ascii_hexdigit().then_some(p + 1),
        Never(_) => None,
    }
}

/// All terminals that match at `p`, as a set and as (terminal, end) pairs.
pub fn matches(g: &Grammar, s: &str, p: usize, ctx: &Ctx) -> (Bits, Vec<(u32, usize)>) {
    let mut set = Bits::new(g.terms.len());
    let mut out = vec![];
    if p >= s.len() { return (set, out) }
    let mut add = |t: u32, e: usize| { set.set(t as usize); out.push((t, e)) };
    if let Some(e) = word_end(s, p) {
        let w = &s[p..e];
        if let Some(v) = g.words.get(&w.to_uppercase()) {
            for &t in v {
                if let Term::Lit { text, case_sensitive, .. } = &g.terms[t as usize] {
                    if !case_sensitive || text == w { add(t, e) }
                }
            }
        }
    }
    if let Some(v) = g.symbols.get(&s.as_bytes()[p].to_ascii_uppercase()) {
        for &t in v {
            if let Term::Lit { text, case_sensitive, boundary } = &g.terms[t as usize] {
                let Some(x) = s.as_bytes().get(p..p + text.len()) else { continue };
                let hit = if *case_sensitive { x == text.as_bytes() } else { x.eq_ignore_ascii_case(text.as_bytes()) };
                if hit && (!boundary || bounded(s, p + text.len()).is_some()) { add(t, p + text.len()) }
            }
        }
    }
    for (c, t) in &g.classes {
        if ctx.chars && !matches!(c, Class::Space | Class::Hexit) { continue }
        if let Some(e) = if ctx.chars { scan(c, s, p, &Ctx::default()) } else { scan(c, s, p, ctx) } { add(*t, e) }
    }
    (set, out)
}
