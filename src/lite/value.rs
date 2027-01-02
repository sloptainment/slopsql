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
pub fn text(s: impl AsRef<str>) -> Cell { let b = s.as_ref().as_bytes(); if b.contains(&0xf4) { Text(plain(b).into()) } else { Text(b.into()) } }
/// Text need not be valid UTF-8. In a `String`, a byte that is not stands as one of the last
/// private characters, U+10FE80 to U+10FEFF, and so do the bytes of such a character itself.
pub fn lossless(t: &[u8]) -> String {
    let odd = |t: &[u8]| t.contains(&0xf4) && t.windows(3).any(|w| w[0] == 0xf4 && w[1] == 0x8f && matches!(w[2], 0xba | 0xbb));
    if !odd(t) { if let Ok(s) = std::str::from_utf8(t) { return s.into() } }
    let mut o = String::with_capacity(t.len() + 16);
    let hide = |o: &mut String, b: &[u8]| for c in b { o.push(char::from_u32(0x10_fe00 + *c as u32).expect("private use")) };
    for c in t.utf8_chunks() {
        for c in c.valid().chars() { if (0x10_fe80..=0x10_feff).contains(&(c as u32)) { hide(&mut o, c.encode_utf8(&mut [0; 4]).as_bytes()) } else { o.push(c) } }
        hide(&mut o, c.invalid());
    }
    o
}
/// Adds a character to such a string.
pub fn push(o: &mut String, c: char) { if (0x10_fe80..=0x10_feff).contains(&(c as u32)) { *o += &lossless(c.encode_utf8(&mut [0; 4]).as_bytes()) } else { o.push(c) } }
/// The bytes behind such a string.
fn plain(b: &[u8]) -> Vec<u8> {
    let (mut o, mut i) = (Vec::with_capacity(b.len()), 0);
    while i < b.len() { if b.len() - i > 3 && b[i] == 0xf4 && b[i + 1] == 0x8f && matches!(b[i + 2], 0xba | 0xbb) { o.push((b[i + 2] - 0xba) * 64 + b[i + 3]); i += 4 } else { o.push(b[i]); i += 1 } }
    o
}
/// Where the character that starts at `i` ends, by SQLite's rule: a first byte takes all that are not.
#[inline]
pub fn char_end(b: &[u8], i: usize) -> usize { let mut j = i + 1; if b[i] >= 0x80 { while b.get(j).is_some_and(|c| c & 0xc0 == 0x80) { j += 1 } } j }
pub fn char_count(b: &[u8]) -> usize { let (mut i, mut n) = (0, 0); while i < b.len() { i = if b[i] < 0x80 { i + 1 } else { char_end(b, i) }; n += 1 } n }
/// The number of each character, as SQLite reads them.
pub fn codes(b: &[u8]) -> Vec<u32> {
    let (mut v, mut i) = (Vec::with_capacity(b.len()), 0);
    while i < b.len() {
        let c = b[i];
        // a stray one is a character of its own here
        let e = if c < 0xc0 { i + 1 } else { char_end(b, i) };
        v.push(if c < 0xc0 { c as u32 } else {
            let first = match c { 0..0xe0 => c & 0x1f, 0xe0..0xf0 => c & 15, 0xf0..0xf8 => c & 7, 0xf8..0xfc => c & 3, 0xfc | 0xfd => c & 1, _ => 0 } as u32;
            let n = b[i + 1..e].iter().fold(first, |n, c| n << 6 | (c & 0x3f) as u32);
            if n < 0x80 || n & 0xffff_f800 == 0xd800 || n & 0xffff_fffe == 0xfffe { 0xfffd } else { n }
        });
        i = e;
    }
    v
}
pub fn int(b: bool) -> Cell { Int(b as i64) }

pub fn real_text(f: f64) -> String {
    if f.is_infinite() { return if f > 0.0 { "Inf" } else { "-Inf" }.into() }
    if f == 0.0 { return "0.0".into() }
    let (d, e) = decimal(f.abs(), 17, 17);
    let d = d.trim_end_matches('0');
    place(if f < 0.0 { "-" } else { "" }, d, e, 17)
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
pub fn string(c: &Cell) -> String { match c { Null => String::new(), Int(i) => i.to_string(), Real(f) => real_text(*f), Text(t) | Blob(t) => lossless(t) } }
/// As a C string, which ends at the first NUL.
pub fn short(c: &Cell) -> String { let mut s = string(c); if let Some(i) = s.find('\0') { s.truncate(i) } s }
pub fn until_nul(b: &[u8]) -> &[u8] { &b[..b.iter().position(|c| *c == 0).unwrap_or(b.len())] }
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
    // a NUL ends the text here
    let whole = b[i..].iter().find(|c| !space(c)).is_none_or(|c| *c == 0);
    (match t.parse::<i64>() { Ok(n) if !real && b.get(i) != Some(&0) => Int(n), _ => Real(t.parse().unwrap_or(0.0)) }, whole)
}
/// The integer a float stands for, if it is one that SQLite stores as such.
pub fn whole(f: f64) -> Option<i64> { let i = f as i64; (i as f64 == f && i < i64::MAX && (i != 0 || !f.is_sign_negative())).then_some(i) }
/// The integer that a float compares equal to.
pub fn equal_int(f: f64) -> Option<i64> { (f as i64 as f64 == f && f < 9223372036854775808.0).then_some(f as i64) }
fn close(i: i64) -> bool { (-2251799813685248..2251799813685248).contains(&i) }
/// For arithmetic: a number from anything.
pub fn to_num(c: &Cell) -> Cell { match c { Text(t) | Blob(t) => match endless(t) { Some(f) => Real(f), None => read_number(t).0 }, c => c.clone() } }
/// Infinity as SQLite writes it, which is a number where one is needed, but not for a column.
fn endless(t: &[u8]) -> Option<f64> { let (neg, b) = match t { [b'-', b @ ..] => (true, b), [b'+', b @ ..] => (false, b), b => (false, b) }; (b.len() == 3 && b.eq_ignore_ascii_case(b"inf")).then_some(if neg { f64::NEG_INFINITY } else { f64::INFINITY }) }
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
#[inline(always)]
pub fn apply(c: Cell, a: Aff) -> Cell {
    match (a, &c) { (_, Null) | (Aff::Numeric | Aff::Integer | Aff::Blob, Int(_)) | (Aff::Text | Aff::Blob, Text(_)) => c, _ => apply_(c, a) }
}
fn apply_(c: Cell, a: Aff) -> Cell {
    match (a, &c) {
        (Aff::Text, Int(_) | Real(_)) => to_text(&c),
        (Aff::Numeric | Aff::Integer, Real(f)) => whole(*f).map_or(c, Int),
        (Aff::Numeric | Aff::Integer | Aff::Real, Text(t)) => match read_number(t) { (n, true) => match n { Real(f) if f == i64::MIN as f64 => n, Real(f) if a != Aff::Real => whole(f).map_or(n, Int), Int(i) if a == Aff::Real => Real(i as f64), n => n }, _ => c },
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

/// LIKE for patterns that are plain words between `%`s, without a look at characters. `None` for others.
#[inline]
pub fn like_plain(p: &[u8], s: &[u8]) -> Option<bool> {
    if p.iter().any(|c| *c == b'_' || *c == 0) { return None }
    let same = |a: &[u8], b: &[u8]| a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a == b || a.eq_ignore_ascii_case(b));
    let Some(i) = p.iter().position(|c| *c == b'%') else { return Some(same(p, s)) };
    let j = p.iter().rposition(|c| *c == b'%').expect("there is one");
    let (a, z) = (&p[..i], &p[j + 1..]);
    if s.len() < a.len() + z.len() || !same(a, &s[..a.len()]) || !same(z, &s[s.len() - z.len()..]) { return Some(false) }
    let mut s = &s[a.len()..s.len() - z.len()];
    for w in p[i..=j].split(|c| *c == b'%').filter(|w| !w.is_empty()) {
        let (x, y) = (w[0].to_ascii_lowercase(), w[0].to_ascii_uppercase());
        let mut k = 0;
        loop {
            if k + w.len() > s.len() { return Some(false) }
            if (s[k] == x || s[k] == y) && same(w, &s[k..k + w.len()]) { break }
            k += 1;
        }
        s = &s[k + w.len()..];
    }
    Some(true)
}
/// A word to look for anywhere, for `LIKE '%word%'`: as it is in small letters.
pub fn word_of(p: &[u8]) -> Option<Vec<u8>> {
    let w = p.strip_prefix(b"%")?.strip_suffix(b"%")?;
    (!w.is_empty() && !w.iter().any(|c| matches!(c, b'_' | b'%' | 0))).then(|| w.to_ascii_lowercase())
}
#[inline]
pub fn has_word(s: &[u8], w: &[u8]) -> bool {
    let (a, b) = (w[0], w[w.len() - 1]);
    let low = |c: u8| if c.is_ascii_uppercase() { c | 32 } else { c };
    if s.len() < w.len() { return false }
    let last = w.len() - 1;
    (0..s.len() - last).any(|i| low(s[i]) == a && low(s[i + last]) == b && s[i..=i + last].iter().zip(w).all(|(x, y)| low(*x) == *y))
}
pub fn like(p: &[u8], s: &[u8], esc: Option<u32>, glob: bool, case: bool) -> bool {
    // most patterns are plain words between `%`s
    if let (None, false, false) = (esc, glob, case) { if let Some(y) = like_plain(p, s) { return y } }
    pattern(&codes(p), &codes(s), esc, glob, case)
}
fn pattern(p: &[u32], s: &[u32], esc: Option<u32>, glob: bool, case: bool) -> bool {
    let (many, one) = if glob { (b'*' as u32, b'?' as u32) } else { (b'%' as u32, b'_' as u32) };
    let low = |c: u32| if (65..=90).contains(&c) { c | 32 } else { c };
    let same = |a: u32, b: u32| a == b || (!glob && !case && low(a) == low(b));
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
                else if glob && c == b'[' as u32 { if let Some((hit, e)) = class(&p[i + 1..], d) { if hit { i += 1 + e; j += 1; ok = true } } }
                else if same(c, d) { i += 1; j += 1; ok = true }
            }
        } else if j == s.len() { return true }
        if ok { continue }
        match back { Some((a, b)) if b < s.len() => { back = Some((a, b + 1)); (i, j) = (a, b + 1) } _ => return false }
    }
}
/// Is `d` in the set that starts here? And where the set ends.
fn class(p: &[u32], d: u32) -> Option<(bool, usize)> {
    let mut i = 0;
    let not = p.first() == Some(&(b'^' as u32));
    if not { i += 1 }
    let (mut hit, start) = (false, i);
    while let Some(&c) = p.get(i) {
        if c == b']' as u32 && i > start { return Some((hit != not, i + 1)) }
        if p.get(i + 1) == Some(&(b'-' as u32)) && p.get(i + 2).is_some_and(|e| *e != b']' as u32) { hit |= c <= d && d <= p[i + 2]; i += 3 } else { hit |= c == d; i += 1 }
    }
    None
}

/// The first `n` decimal digits of a positive number, at most `most`, rounded half up, and the
/// power of ten of the first one. No digits if it rounds to 0. As in SQLite, 18 or 19 digits are
/// worked out first: 18 for the power of two below the number.
fn decimal(a: f64, n: i32, most: i32) -> (String, i32) {
    if a == 0.0 { return ("0".into(), 0) }
    let (d, e) = digits_of(a);
    if n == 17 && most >= 17 && d.len() > 16 {
        // seventeen digits always read back as the same number, but fifteen are nicer if they do too
        let (x, y) = cut(d.clone(), e, 17);
        if x.len() == 17 && (x.as_bytes()[13..16] == *b"000" || x.as_bytes()[14..16] == *b"99") { let (x, y) = cut(d.clone(), e, 15); if format!("{}.{}e{y}", &x[..1], &x[1..]).parse() == Ok(a) { return (x, y) } }
        return (x, y);
    }
    cut(d, e, n.min(most))
}
fn digits_of(a: f64) -> (Vec<u8>, i32) {
    let s = format!("{a:.17e}");
    let top: i32 = s.split_once('e').expect("an exponent").1.parse().expect("a number");
    let bits = a.to_bits();
    // the power of two at or below it
    let two = match (bits >> 52) as i32 { 0 => 63 - bits.leading_zeros() as i32 - 1074, x => x - 1023 };
    let s = if top > (two as f64 * std::f64::consts::LOG10_2).floor() as i32 { format!("{a:.18e}") } else { s };
    let (m, e) = s.split_once('e').expect("an exponent");
    (m.bytes().filter(|c| *c != b'.').collect(), e.parse().expect("a number"))
}
fn cut(mut d: Vec<u8>, mut e: i32, n: i32) -> (String, i32) {
    if n < 0 { return (String::new(), e) }
    if (n as usize) < d.len() {
        let up = d[n as usize] >= b'5';
        d.truncate(n as usize);
        if up {
            let mut i = d.len();
            loop { if i == 0 { d.insert(0, b'1'); e += 1; if d.len() > 1 { d.pop(); } break } i -= 1; if d[i] == b'9' { d[i] = b'0' } else { d[i] += 1; break } }
        }
    }
    (String::from_utf8(d).expect("ASCII"), e)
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
        // the first so many bytes, or with `!` characters
        let part = |s: String, n: Option<usize>| match n { None => s, Some(n) => { let b = plain(s.as_bytes()); let mut e = if alt2 { 0 } else { n.min(b.len()) }; if alt2 { for _ in 0..n { if e < b.len() { e = if b[e] < 0xc0 { e + 1 } else { char_end(&b, e) } } } } lossless(&b[..e]) } };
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
                    let sci = |n: i32| -> (String, i32) { let (mut d, e) = decimal(a, n, most); while (d.len() as i32) < n { d.push('0') } (d, e) };
                    let point = |d: &str, e: i32| -> String { let n = d.len() as i32 - 1 - e; if n <= 0 { format!("{d}{}", "0".repeat(-n as usize)) } else if e < 0 { format!("0.{}{d}", "0".repeat((-e - 1) as usize)) } else { format!("{}.{}", &d[..e as usize + 1], &d[e as usize + 1..]) } };
                    let trim = |s: String| if s.contains('.') { let t = s.trim_end_matches('0').trim_end_matches('.').to_string(); if alt2 && !t.contains('.') { t + ".0" } else { t } } else if alt2 { s + ".0" } else { s };
                    match k {
                        'f' => {
                            let top = decimal(a, 19, 19).1;
                            let (d, e) = decimal(a, top + 1 + p as i32, most);
                            let d = if d.is_empty() { "0".into() } else { point(&d, e) };
                            let have = d.split_once('.').map_or(0, |x| x.1.len());
                            let d = if p > have { format!("{d}{}{}", if have == 0 { "." } else { "" }, "0".repeat(p - have)) } else if p == 0 { d.split('.').next().unwrap_or("0").to_string() } else { d };
                            let d = if alt2 { trim(d) } else if alt && !d.contains('.') { d + "." } else { d };
                            match d.split_once('.') { Some((a, b)) => format!("{}.{b}", commas(a.into())), None => commas(d) }
                        }
                        'e' | 'E' => { let (d, e) = sci(p as i32 + 1); let m = point(&d, 0); let m = if alt2 { trim(m) } else if alt && !m.contains('.') { m + "." } else { m }; format!("{m}{}{}{:02}", if k == 'E' { 'E' } else { 'e' }, if e < 0 { '-' } else { '+' }, e.abs()) }
                        _ => {
                            let p = p.max(1) as i32;
                            let (d, e) = sci(p);
                            let cut = |s: String| if alt { s } else { trim(s) };
                            if e < -4 || e >= p { format!("{}{}{}{:02}", cut(point(&d, 0)), if k == 'G' { 'E' } else { 'e' }, if e < 0 { '-' } else { '+' }, e.abs()) } else { cut(point(&d, e)) }
                        }
                    }
                }
            }
            'c' => { let s = args.next().map_or(String::new(), short); let b = plain(s.as_bytes()); let b = if b.is_empty() { vec![0] } else { b }; let e = if b[0] >= 0xc0 { char_end(&b, 0).min(4) } else { 1 }; lossless(&b[..e]).repeat(prec.unwrap_or(1).max(1)) }
            's' | 'z' => part(args.next().map_or(String::new(), short), prec),
            'q' | 'Q' | 'w' => { let a = args.next(); let q = if k == 'w' { '"' } else { '\'' }; match a { None | Some(Null) => if k == 'Q' { "NULL".into() } else { "(NULL)".into() }, Some(a) => { let s = part(short(a), prec).replace(q, &format!("{q}{q}")); if k == 'Q' { format!("'{s}'") } else { s } } } }
            _ => return out,
        };
        if let Some(pre) = number {
            if zero && !left { while s.chars().count() + pre.len() < width { s.insert(0, '0') } }
            s.insert_str(0, &pre);
        }
        let b = plain(s.as_bytes());
        let n = if alt2 || k == 'c' { b.iter().filter(|c| **c & 0xc0 != 0x80).count() } else { b.len() };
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
        Text(_) => format!("'{}'", short(c).replace('\'', "''")),
        Blob(b) => format!("X'{}'", b.iter().map(|c| format!("{c:02X}")).collect::<String>()),
    }
}
