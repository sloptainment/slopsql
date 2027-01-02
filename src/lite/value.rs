//! SQLite's conversions between types, and how it writes numbers.
use crate::sqlite::{compare, Cell, Collation};
use std::cmp::Ordering;
pub use crate::sqlite::Cell::{Blob, Int, Null, Real, Text};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Aff { Blob, Text, Numeric, Integer, Real }
impl Aff {
    /// From a declared type.
    pub fn of(t: &str) -> Aff {
        let t = t.to_ascii_uppercase();
        let has = |w: &str| t.contains(w);
        if has("INT") { Aff::Integer } else if has("CHAR") || has("CLOB") || has("TEXT") { Aff::Text } else if t.is_empty() || has("BLOB") { Aff::Blob } else if has("REAL") || has("FLOA") || has("DOUB") { Aff::Real } else { Aff::Numeric }
    }
    pub fn is_num(self) -> bool { matches!(self, Aff::Numeric | Aff::Integer | Aff::Real) }
}
pub fn text(s: impl AsRef<str>) -> Cell { Text(s.as_ref().as_bytes().into()) }
pub fn int(b: bool) -> Cell { Int(b as i64) }

pub fn real_text(f: f64) -> String {
    if f.is_infinite() { return if f > 0.0 { "Inf" } else { "-Inf" }.into() }
    if f == 0.0 { return "0.0".into() }
    // the shortest digits that read back as the same number
    // but the smallest numbers, which have few good digits, with seventeen all the same
    let s = if f.abs() < f64::MIN_POSITIVE { let s = format!("{f:.16e}"); let (m, e) = s.split_once('e').expect("an exponent"); format!("{}e{e}", m.trim_end_matches('0')) } else { format!("{f:e}") };
    let (m, e) = s.split_once('e').expect("an exponent");
    let e: i32 = e.parse().expect("a number");
    let (neg, m) = match m.strip_prefix('-') { Some(m) => ("-", m), None => ("", m) };
    let d: String = m.chars().filter(|c| *c != '.').collect();
    place(neg, &d, e, 17)
}
/// Puts digits `d`, the first worth 10^e, in plain form, or with an exponent if that is above `most`.
fn place(neg: &str, d: &str, e: i32, most: i32) -> String {
    let frac = |s: &str| if s.is_empty() { "0".to_string() } else { s.to_string() };
    if e < -4 || e >= most { return format!("{neg}{}.{}e{}{:02}", &d[..1], frac(&d[1..]), if e < 0 { '-' } else { '+' }, e.abs()) }
    if e < 0 { return format!("{neg}0.{}{d}", "0".repeat(-e as usize - 1)) }
    let n = e as usize + 1;
    if d.len() <= n { format!("{neg}{d}{}.0", "0".repeat(n - d.len())) } else { format!("{neg}{}.{}", &d[..n], &d[n..]) }
}

/// Text as SQLite sees it when asked for a string.
pub fn to_text(c: &Cell) -> Cell { match c { Int(i) => text(i.to_string()), Real(f) => text(real_text(*f)), Blob(b) => Text(b.clone()), c => c.clone() } }
pub fn string(c: &Cell) -> String { match c { Null => String::new(), Int(i) => i.to_string(), Real(f) => real_text(*f), Text(t) | Blob(t) => String::from_utf8_lossy(t).into_owned() } }
pub fn bytes(c: &Cell) -> std::borrow::Cow<'_, [u8]> { match c { Text(t) | Blob(t) => (&t[..]).into(), c => string(c).into_bytes().into() } }

/// The number at the start of a text, and whether it is all there is but for spaces.
pub fn read_number(b: &[u8]) -> (Cell, bool) {
    let space = |c: &u8| matches!(c, b' ' | 9..=13);
    let a = b.iter().take_while(|c| space(c)).count();
    let digits = |mut i: usize| { while b.get(i).is_some_and(u8::is_ascii_digit) { i += 1 } i };
    let s = a + matches!(b.get(a), Some(b'-' | b'+')) as usize;
    let mut i = digits(s);
    let (mut real, mut some) = (false, i > s);
    if b.get(i) == Some(&b'.') { let j = digits(i + 1); if some || j > i + 1 { real = true; some = true; i = j } }
    if !some { return (Int(0), false) }
    if matches!(b.get(i), Some(b'e' | b'E')) { let k = i + 1 + matches!(b.get(i + 1), Some(b'-' | b'+')) as usize; let j = digits(k); if j > k { real = true; i = j } }
    let t = std::str::from_utf8(&b[a..i]).expect("ASCII");
    let whole = b[i..].iter().all(space);
    (match t.parse::<i64>() { Ok(n) if !real => Int(n), _ => Real(t.parse().unwrap_or(0.0)) }, whole)
}
/// The integer a float stands for, if it is one that SQLite stores as such.
pub fn whole(f: f64) -> Option<i64> { let i = f as i64; (i as f64 == f && i > i64::MIN && i < i64::MAX).then_some(i) }
fn close(i: i64) -> bool { (-2251799813685248..2251799813685248).contains(&i) }
/// For arithmetic: a number from anything.
pub fn to_num(c: &Cell) -> Cell { match c { Text(t) | Blob(t) => read_number(t).0, c => c.clone() } }
pub fn to_real(c: &Cell) -> f64 { match to_num(c) { Int(i) => i as f64, Real(f) => f, _ => 0.0 } }
pub fn to_int(c: &Cell) -> i64 {
    match c {
        Int(i) => *i,
        Real(f) => *f as i64,
        // only the digits before anything else
        Text(t) | Blob(t) => { let b = &t[..]; let a = b.iter().take_while(|c| matches!(c, b' ' | 9..=13)).count(); let s = a + matches!(b.get(a), Some(b'-' | b'+')) as usize; let e = s + b[s..].iter().take_while(|c| c.is_ascii_digit()).count(); let t = std::str::from_utf8(&b[a..e]).expect("ASCII"); t.parse().unwrap_or_else(|_| if e == s { 0 } else if b[a] == b'-' { i64::MIN } else { i64::MAX }) }
        Null => 0,
    }
}
pub fn truth(c: &Cell) -> Option<bool> { match c { Null => None, Int(i) => Some(*i != 0), Real(f) => Some(*f != 0.0), c => Some(to_real(c) != 0.0) } }

/// Converts a value as a column of this affinity does when it is stored.
pub fn apply(c: Cell, a: Aff) -> Cell {
    match (a, &c) {
        (Aff::Text, Int(_) | Real(_)) => to_text(&c),
        (Aff::Numeric | Aff::Integer, Real(f)) => match whole(*f) { Some(i) if close(i) || a == Aff::Integer => Int(i), _ => c },
        (Aff::Numeric | Aff::Integer | Aff::Real, Text(t)) => match read_number(t) { (n, true) => match n { Real(f) if a != Aff::Real => match whole(f) { Some(i) if close(i) => Int(i), _ => Real(f) }, Int(i) if a == Aff::Real => Real(i as f64), n => n }, _ => c },
        (Aff::Real, Int(i)) => Real(*i as f64),
        _ => c,
    }
}
/// The same for comparisons, where integers need not become floats.
pub fn soften(c: Cell, a: Option<Aff>) -> Cell { match (a, &c) { (None, _) => c, (Some(Aff::Text), Int(_) | Real(_)) => to_text(&c), (Some(Aff::Numeric), Text(t)) => match read_number(t) { (n, true) => n, _ => c }, _ => c } }
pub fn cast(c: &Cell, ty: &str) -> Cell {
    if matches!(c, Null) { return Null }
    match Aff::of(ty) {
        Aff::Text => match c { Blob(b) => Text(b.clone()), c => to_text(c) },
        Aff::Blob => match c { Int(_) | Real(_) => match to_text(c) { Text(t) => Blob(t), c => c }, Text(t) => Blob(t.clone()), c => c.clone() },
        Aff::Integer => Int(to_int(c)),
        Aff::Real => Real(to_real(c)),
        Aff::Numeric => match c { Int(_) | Real(_) => c.clone(), c => match to_num(c) { Real(f) => match whole(f) { Some(i) if close(i) => Int(i), _ => Real(f) }, n => n } },
    }
}

/// Order for sorting and for DISTINCT: NULLs are equal and come first.
pub fn order(a: &Cell, b: &Cell, c: Collation) -> Ordering { compare(a, b, c) }

pub fn like(p: &[u8], s: &[u8], esc: Option<char>, glob: bool) -> bool {
    let (Ok(p), Ok(s)) = (std::str::from_utf8(p), std::str::from_utf8(s)) else { let f = |b: &[u8]| String::from_utf8_lossy(b).into_owned(); return pattern(&f(p).chars().collect::<Vec<_>>(), &f(s).chars().collect::<Vec<_>>(), esc, glob) };
    // most patterns are plain words between `%`s
    pattern(&p.chars().collect::<Vec<_>>(), &s.chars().collect::<Vec<_>>(), esc, glob)
}
fn pattern(p: &[char], s: &[char], esc: Option<char>, glob: bool) -> bool {
    let (many, one) = if glob { ('*', '?') } else { ('%', '_') };
    let same = |a: char, b: char| a == b || (!glob && a.eq_ignore_ascii_case(&b));
    let (mut i, mut j) = (0, 0);
    // where to try again: after the last `many`, one character further
    let mut back: Option<(usize, usize)> = None;
    loop {
        let mut ok = false;
        if let Some(&c) = p.get(i) {
            if Some(c) == esc { if let (Some(e), Some(d)) = (p.get(i + 1), s.get(j)) { if same(*e, *d) { i += 2; j += 1; ok = true } } }
            else if c == many { i += 1; back = Some((i, j)); ok = true }
            else if let Some(&d) = s.get(j) {
                if c == one { i += 1; j += 1; ok = true }
                else if glob && c == '[' { if let Some((hit, e)) = class(&p[i + 1..], d) { if hit { i += 1 + e; j += 1; ok = true } } }
                else if same(c, d) { i += 1; j += 1; ok = true }
            }
        } else if j == s.len() { return true }
        if ok { continue }
        match back { Some((a, b)) if b < s.len() => { back = Some((a, b + 1)); (i, j) = (a, b + 1) } _ => return false }
    }
}
/// Is `d` in the set that starts here? And where the set ends.
fn class(p: &[char], d: char) -> Option<(bool, usize)> {
    let mut i = 0;
    let not = p.first() == Some(&'^');
    if not { i += 1 }
    let (mut hit, start) = (false, i);
    while let Some(&c) = p.get(i) {
        if c == ']' && i > start { return Some((hit != not, i + 1)) }
        if p.get(i + 1) == Some(&'-') && p.get(i + 2).is_some_and(|e| *e != ']') { hit |= c <= d && d <= p[i + 2]; i += 3 } else { hit |= c == d; i += 1 }
    }
    None
}

/// SQLite's printf, also called format.
pub fn printf(f: &str, args: &[Cell]) -> String {
    let (mut out, mut args, c) = (String::new(), args.iter(), f.chars().collect::<Vec<_>>());
    let mut i = 0;
    while i < c.len() {
        if c[i] != '%' { out.push(c[i]); i += 1; continue }
        i += 1;
        let (mut left, mut plus, mut space, mut alt, mut alt2, mut zero, mut comma) = (false, false, false, false, false, false, false);
        while let Some(x) = c.get(i) { match x { '-' => left = true, '+' => plus = true, ' ' => space = true, '#' => alt = true, '!' => alt2 = true, '0' => zero = true, ',' => comma = true, _ => break } i += 1 }
        let mut num = |i: &mut usize, left: &mut bool| -> Option<usize> {
            if c.get(*i) == Some(&'*') { *i += 1; let n = args.next().map_or(0, to_int); if n < 0 { *left = true } return Some(n.unsigned_abs().min(1_000_000) as usize) }
            let a = *i;
            while c.get(*i).is_some_and(char::is_ascii_digit) { *i += 1 }
            (*i > a).then(|| c[a..*i].iter().collect::<String>().parse().unwrap_or(1_000_000).min(1_000_000))
        };
        let width = num(&mut i, &mut left).unwrap_or(0);
        let prec = if c.get(i) == Some(&'.') { i += 1; Some(num(&mut i, &mut false).unwrap_or(0)) } else { None };
        while matches!(c.get(i), Some('l' | 'h')) { i += 1 }
        let Some(&k) = c.get(i) else { break };
        i += 1;
        let sign = |neg: bool| if neg { "-" } else if plus { "+" } else if space { " " } else { "" };
        let commas = |d: String| if comma { let n = d.len(); d.chars().enumerate().flat_map(|(i, c)| (i > 0 && (n - i) % 3 == 0).then_some(',').into_iter().chain([c])).collect() } else { d };
        // sign or prefix, and digits
        let mut number = None;
        let mut s = match k {
            '%' => { out.push('%'); continue }
            'd' | 'i' | 'u' => { let v = args.next().map_or(0, to_int); let mut d = if k == 'u' { (v as u64).to_string() } else { v.unsigned_abs().to_string() }; if let Some(p) = prec { while d.len() < p { d.insert(0, '0') } } number = Some(if k == 'u' { String::new() } else { sign(v < 0).to_string() }); commas(d) }
            'x' | 'X' | 'o' | 'p' => { let v = args.next().map_or(0, to_int); let mut d = match k { 'o' => format!("{v:o}"), 'x' => format!("{v:x}"), _ => format!("{v:X}") }; if let Some(p) = prec { while d.len() < p { d.insert(0, '0') } } number = Some(if alt && v != 0 { match k { 'o' => "0", 'x' => "0x", _ => "0X" } } else { "" }.to_string()); commas(d) }
            'f' | 'e' | 'E' | 'g' | 'G' => {
                let v = args.next().map_or(0.0, to_real);
                number = Some(sign(v < 0.0).to_string());
                let a = v.abs();
                let p = prec.unwrap_or(6);
                if v.is_nan() { number = None; "NaN".into() } else if v.is_infinite() { if zero { "9.0e+999".into() } else { "Inf".into() } } else {
                    // no more digits than a float really has
                    let most = if alt2 { 26 } else { 16 };
                    let sci = |p: usize| -> String { let s = format!("{a:.*e}", p.min(most - 1)); let (m, e) = s.split_once('e').expect("an exponent"); let e: i32 = e.parse().expect("a number"); let m = if p > most - 1 { format!("{m}{}", "0".repeat(p - most + 1)) } else { m.to_string() }; format!("{m}e{}{:02}", if e < 0 { '-' } else { '+' }, e.abs()) };
                    match k {
                        'f' => {
                            let e = if a == 0.0 { 0 } else { a.log10().floor() as i32 + 1 };
                            let keep = (most as i32 - e).max(0) as usize;
                            let d = if e > most as i32 { let s = format!("{a:.*e}", most - 1); let (m, x) = s.split_once('e').expect("an exponent"); let x: usize = x.parse().expect("a number"); let m: String = m.chars().filter(|c| *c != '.').collect(); format!("{m}{}{}{}", "0".repeat((x + 1).saturating_sub(m.len())), if p > 0 { "." } else { "" }, "0".repeat(p)) }
                                else if p > keep { format!("{a:.keep$}{}{}", if keep == 0 { "." } else { "" }, "0".repeat(p - keep)) } else { format!("{a:.p$}") };
                            let d = if alt2 && d.contains('.') { let t = d.trim_end_matches('0'); if t.ends_with('.') { format!("{t}0") } else { t.into() } } else if (alt2 || alt) && !d.contains('.') { format!("{d}.{}", if alt2 { "0" } else { "" }) } else { d };
                            match d.split_once('.') { Some((a, b)) => format!("{}.{b}", commas(a.into())), None => commas(d) }
                        }
                        'e' | 'E' => { let s = sci(p); if k == 'E' { s.to_uppercase() } else { s } }
                        _ => {
                            let p = p.max(1);
                            let s = sci(p - 1);
                            let (m, e) = s.split_once('e').expect("an exponent");
                            let e: i32 = e.parse().expect("a number");
                            let trim = |s: String| if s.contains('.') && !alt { let t = s.trim_end_matches('0').trim_end_matches('.').to_string(); if alt2 && !t.contains('.') { t + ".0" } else { t } } else { s };
                            let s = if e < -4 || e >= p as i32 { let m = trim(m.into()); format!("{m}e{}{:02}", if e < 0 { '-' } else { '+' }, e.abs()) } else { trim(format!("{a:.*}", (p as i32 - 1 - e).max(0) as usize)) };
                            if k == 'G' { s.to_uppercase() } else { s }
                        }
                    }
                }
            }
            'c' => { let s = args.next().map_or(String::new(), string); let c = s.chars().next().map_or(String::new(), |c| c.to_string()); c.repeat(prec.unwrap_or(1).max(1)) }
            's' | 'z' => { let s = args.next().map_or(String::new(), string); match prec { Some(p) => s.chars().take(p).collect(), None => s } }
            'q' | 'Q' | 'w' => { let a = args.next(); let q = if k == 'w' { '"' } else { '\'' }; match a { None | Some(Null) => if k == 'Q' { "NULL".into() } else { "(NULL)".into() }, Some(a) => { let s = string(a); let s: String = match prec { Some(p) => s.chars().take(p).collect(), None => s }; let s = s.replace(q, &format!("{q}{q}")); if k == 'Q' { format!("'{s}'") } else { s } } } }
            _ => return out,
        };
        if let Some(pre) = number {
            if zero && !left { while s.chars().count() + pre.len() < width { s.insert(0, '0') } }
            s.insert_str(0, &pre);
        }
        let n = s.chars().count();
        let pad = " ".repeat(width.saturating_sub(n));
        if left { out += &s; out += &pad } else { out += &pad; out += &s }
    }
    out
}
pub fn quote(c: &Cell) -> String {
    match c {
        Null => "NULL".into(),
        Real(f) if f.is_infinite() => if *f > 0.0 { "9.0e+999" } else { "-9.0e+999" }.into(),
        Int(_) | Real(_) => string(c),
        Text(_) => { let s = string(c); format!("'{}'", s.split('\0').next().unwrap_or("").replace('\'', "''")) }
        Blob(b) => format!("X'{}'", b.iter().map(|c| format!("{c:02X}")).collect::<String>()),
    }
}
