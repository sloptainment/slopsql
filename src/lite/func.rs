//! SQLite's built-in functions.
use super::value::*;
use super::{date, json};
use crate::sqlite::{compare, Cell, Collation};
use std::collections::HashSet;

/// What functions may ask of the connection.
pub struct World { pub changes: i64, pub total: i64, pub last: i64, pub now: i64, pub seed: u64, pub case: bool }
impl World {
    /// The time in milliseconds since 1970, which stays the same for all of a statement.
    fn now(&mut self) -> i64 { if self.now == 0 { self.now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.as_millis() as i64) } self.now }
    pub fn random(&mut self) -> i64 { let mut x = self.seed; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.seed = x; x.wrapping_mul(0x2545_f491_4f6c_dd1d) as i64 }
}

/// How many arguments each function takes: fewest and most.
const ARGS: &[(&str, usize, usize)] = &[
    ("abs", 1, 1), ("changes", 0, 0), ("char", 0, 999), ("coalesce", 2, 999), ("concat", 1, 999), ("concat_ws", 2, 999), ("format", 0, 999), ("glob", 2, 2), ("hex", 1, 1), ("ifnull", 2, 2), ("iif", 2, 999), ("if", 2, 999), ("instr", 2, 2), ("last_insert_rowid", 0, 0), ("length", 1, 1), ("like", 2, 3), ("likelihood", 2, 2), ("likely", 1, 1), ("lower", 1, 1), ("ltrim", 1, 2), ("max", 2, 999), ("min", 2, 999), ("nullif", 2, 2), ("octet_length", 1, 1), ("printf", 0, 999), ("quote", 1, 1), ("random", 0, 0), ("randomblob", 1, 1), ("replace", 3, 3), ("round", 1, 2), ("rtrim", 1, 2), ("sign", 1, 1), ("soundex", 1, 1), ("sqlite_source_id", 0, 0), ("sqlite_version", 0, 0), ("substr", 2, 3), ("substring", 2, 3), ("total_changes", 0, 0), ("trim", 1, 2), ("typeof", 1, 1), ("unhex", 1, 2), ("unicode", 1, 1), ("unistr", 1, 1), ("unlikely", 1, 1), ("upper", 1, 1), ("zeroblob", 1, 1),
    ("acos", 1, 1), ("acosh", 1, 1), ("asin", 1, 1), ("asinh", 1, 1), ("atan", 1, 1), ("atan2", 2, 2), ("atanh", 1, 1), ("ceil", 1, 1), ("ceiling", 1, 1), ("cos", 1, 1), ("cosh", 1, 1), ("degrees", 1, 1), ("exp", 1, 1), ("floor", 1, 1), ("ln", 1, 1), ("log", 1, 2), ("log10", 1, 1), ("log2", 1, 1), ("mod", 2, 2), ("pi", 0, 0), ("pow", 2, 2), ("power", 2, 2), ("radians", 1, 1), ("sin", 1, 1), ("sinh", 1, 1), ("sqrt", 1, 1), ("tan", 1, 1), ("tanh", 1, 1), ("trunc", 1, 1),
    ("date", 0, 999), ("time", 0, 999), ("datetime", 0, 999), ("julianday", 0, 999), ("unixepoch", 0, 999), ("strftime", 1, 999), ("timediff", 2, 2), ("current_date", 0, 0), ("current_time", 0, 0), ("current_timestamp", 0, 0),
    ("json", 1, 1), ("json_array", 0, 999), ("json_array_length", 1, 2), ("json_error_position", 1, 1), ("json_extract", 1, 999), ("json_insert", 1, 999), ("json_object", 0, 999), ("json_patch", 2, 2), ("json_pretty", 1, 2), ("json_quote", 1, 1), ("json_remove", 1, 999), ("json_replace", 1, 999), ("json_set", 1, 999), ("json_type", 1, 2), ("json_valid", 1, 2), ("->", 2, 2), ("->>", 2, 2),
];
pub fn known(name: &str) -> Option<(usize, usize)> { ARGS.iter().find(|f| f.0 == name).map(|f| (f.1, f.2)) }
/// Gives the same answer for the same arguments?
pub fn steady(name: &str) -> bool { !matches!(name, "random" | "randomblob" | "changes" | "total_changes" | "last_insert_rowid") }

pub fn call(name: &str, a: &[Cell], json: &[bool], coll: Collation, w: &mut World) -> Result<Cell, String> {
    let chars = |c: &Cell| short(c).chars().collect::<Vec<_>>();
    let real = |f: fn(f64) -> f64| match &a[0] { Null => Null, c => match to_num(c) { Null => Null, n => { if let Text(t) = c { if !read_number(t).1 { return Null } } let r = f(to_real(&n)); if r.is_nan() { Null } else { Real(r) } } } };
    Ok(match name {
        "abs" => match a[0].clone() { Null => Null, Text(_) | Blob(_) => Real(to_real(&a[0]).abs()), Int(i) => Int(i.checked_abs().ok_or("integer overflow")?), Real(f) => Real(f.abs()) },
        "changes" => Int(w.changes), "total_changes" => Int(w.total), "last_insert_rowid" => Int(w.last),
        "char" => text(a.iter().map(|c| char::from_u32(to_int(c) as u32).unwrap_or('\u{fffd}')).collect::<String>()),
        "coalesce" | "ifnull" => a.iter().find(|c| !matches!(c, Null)).cloned().unwrap_or(Null),
        "concat" => text(a.iter().map(string).collect::<String>()),
        "concat_ws" => if matches!(a[0], Null) { Null } else { text(a[1..].iter().filter(|c| !matches!(c, Null)).map(string).collect::<Vec<_>>().join(&string(&a[0]))) },
        "format" | "printf" => match a.first() { None | Some(Null) => Null, Some(f) => text(printf(&string(f), &a[1..])) },
        "glob" | "like" => {
            if a.iter().any(|c| matches!(c, Null)) { return Ok(Null) }
            let esc = if a.len() > 2 { let e = chars(&a[2]); if e.len() != 1 { return Err("ESCAPE expression must be a single character".into()) } Some(e[0]) } else { None };
            if name == "like" && w.case { return Ok(int(like_case(&short(&a[0]), &short(&a[1]), esc))) }
            int(like(until_nul(&bytes(&a[0])), until_nul(&bytes(&a[1])), esc, name == "glob"))
        }
        "hex" => text(bytes(&a[0]).iter().map(|c| format!("{c:02X}")).collect::<String>()),
        "instr" => match (&a[0], &a[1]) {
            (Null, _) | (_, Null) => Null,
            (Blob(x), Blob(y)) => Int(if y.is_empty() { 1 } else { x.windows(y.len()).position(|w| *w == **y).map_or(0, |i| i as i64 + 1) }),
            (x, y) => { let (x, y) = (string(x), string(y)); Int(x.find(&y).map_or(0, |i| x[..i].chars().count() as i64 + 1)) }
        },
        // text counts up to a NUL character
        "length" => match &a[0] { Null => Null, Blob(b) => Int(b.len() as i64), Text(t) => { let t = &t[..t.iter().position(|c| *c == 0).unwrap_or(t.len())]; Int(t.iter().filter(|c| **c & 0xc0 != 0x80).count() as i64) } c => Int(string(c).len() as i64) },
        "octet_length" => match &a[0] { Null => Null, c => Int(bytes(c).len() as i64) },
        "likelihood" | "likely" | "unlikely" => a[0].clone(),
        "lower" | "upper" => match &a[0] { Null => Null, c => { let mut b = bytes(c).into_owned(); if name == "lower" { b.make_ascii_lowercase() } else { b.make_ascii_uppercase() } Text(b.into()) } },
        "ltrim" | "rtrim" | "trim" => {
            if a.iter().any(|c| matches!(c, Null)) { return Ok(Null) }
            let of = if a.len() > 1 { bytes(&a[1]).into_owned() } else { vec![b' '] };
            let mut set: Vec<&[u8]> = vec![];
            let mut i = 0;
            while i < of.len() { let mut j = i + 1; if of[i] >= 0xc0 { while of.get(j).is_some_and(|c| c & 0xc0 == 0x80) { j += 1 } } set.push(&of[i..j]); i = j }
            let b = bytes(&a[0]);
            let mut s = &b[..];
            if name != "rtrim" { while let Some(c) = set.iter().find(|c| s.starts_with(c)) { s = &s[c.len()..] } }
            if name != "ltrim" { while let Some(c) = set.iter().find(|c| s.ends_with(c)) { s = &s[..s.len() - c.len()] } }
            Text(s.into())
        }
        "max" | "min" => {
            if a.iter().any(|c| matches!(c, Null)) { return Ok(Null) }
            let mut b = &a[0];
            for c in &a[1..] { let o = compare(c, b, coll); if if name == "max" { o.is_gt() } else { o.is_le() } { b = c } }
            b.clone()
        }
        "nullif" => if compare(&a[0], &a[1], coll).is_eq() { Null } else { a[0].clone() },
        "quote" => text(quote(&a[0])),
        "random" => Int(w.random()),
        "randomblob" => { let n = to_int(&a[0]).clamp(1, 1_000_000_000) as usize; let mut b = Vec::with_capacity(n + 8); while b.len() < n { b.extend(w.random().to_ne_bytes()) } b.truncate(n); Blob(b.into()) }
        "zeroblob" => { let n = to_int(&a[0]).max(0); if n > 1_000_000_000 { return Err("string or blob too big".into()) } Blob(vec![0; n as usize].into()) }
        "replace" => {
            if a[..2].iter().any(|c| matches!(c, Null)) { return Ok(Null) }
            let (s, p, r) = (bytes(&a[0]), bytes(&a[1]), bytes(&a[2]));
            if p.is_empty() || p[0] == 0 { return Ok(Text(s[..].into())) }
            if matches!(a[2], Null) { return Ok(Null) }
            let (mut o, mut i) = (Vec::with_capacity(s.len()), 0);
            while i < s.len() { if s[i..].starts_with(&p) { o.extend(&r[..]); i += p.len() } else { o.push(s[i]); i += 1 } }
            Text(o.into())
        }
        "round" => {
            if a.iter().any(|c| matches!(c, Null)) { return Ok(Null) }
            let (f, n) = (to_real(&a[0]), a.get(1).map_or(0, to_int).clamp(0, 30) as usize);
            Real(if !(-4503599627370496.0..=4503599627370496.0).contains(&f) { f } else if n == 0 { (f + if f < 0.0 { -0.5 } else { 0.5 }).trunc() + 0.0 } else { printf(&format!("%!.{n}f"), &[Real(f)]).parse().unwrap_or(f) + 0.0 })
        }
        "sign" => match &a[0] { Int(_) | Real(_) => { let f = to_real(&a[0]); Int((f > 0.0) as i64 - (f < 0.0) as i64) } Text(t) if read_number(t).1 => { let f = to_real(&a[0]); Int((f > 0.0) as i64 - (f < 0.0) as i64) } _ => Null },
        "soundex" => {
            let code = |c: char| match c.to_ascii_lowercase() { 'b' | 'f' | 'p' | 'v' => 1, 'c' | 'g' | 'j' | 'k' | 'q' | 's' | 'x' | 'z' => 2, 'd' | 't' => 3, 'l' => 4, 'm' | 'n' => 5, 'r' => 6, _ => 0 };
            let s = string(&a[0]);
            let mut it = s.chars().skip_while(|c| !c.is_ascii_alphabetic());
            let Some(f) = it.next() else { return Ok(text("?000")) };
            let (mut o, mut last) = (f.to_ascii_uppercase().to_string(), code(f));
            for c in it { let k = code(c); if k > 0 { if k != last { last = k; o += &k.to_string() } } else { last = 0 } if o.len() == 4 { break } }
            while o.len() < 4 { o.push('0') }
            text(o)
        }
        "sqlite_version" => text("3.55.0"),
        "sqlite_source_id" => text("slopsql"),
        "substr" | "substring" => {
            if a.iter().any(|c| matches!(c, Null)) { return Ok(Null) }
            let (blob, c, b) = match &a[0] { Blob(b) => (true, vec![], b.to_vec()), c => (false, chars(c), vec![]) };
            let n = if blob { b.len() } else { c.len() } as i64;
            let n = n as i128;
            // without a length, up to the end wherever it starts
            let (mut p, mut k) = (to_int(&a[1]) as i128, a.get(2).map_or(1 << 70, |c| to_int(c) as i128));
            let neg = k < 0;
            if neg { k = -k }
            if p < 0 { p += n; if p < 0 { k = (k + p).max(0); p = 0 } } else if p > 0 { p -= 1 } else if k > 0 { k -= 1 }
            if neg { p -= k; if p < 0 { k += p; p = 0 } }
            let (s, e) = (p.clamp(0, n) as usize, (p + k).clamp(0, n).max(p.clamp(0, n)) as usize);
            if blob { Blob(b[s..e].into()) } else { text(c[s..e].iter().collect::<String>()) }
        }
        "typeof" => text(match &a[0] { Null => "null", Int(_) => "integer", Real(_) => "real", Text(_) => "text", Blob(_) => "blob" }),
        "unhex" => {
            if a.iter().any(|c| matches!(c, Null)) { return Ok(Null) }
            let skip = a.get(1).map_or(vec![], chars);
            let (mut o, mut half) = (vec![], None);
            for c in chars(&a[0]) { match (c.to_digit(16), half) { (Some(d), None) => half = Some(d), (Some(d), Some(h)) => { o.push((h << 4 | d) as u8); half = None } (None, None) if skip.contains(&c) => {} _ => return Ok(Null) } }
            if half.is_some() { Null } else { Blob(o.into()) }
        }
        "unicode" => chars(&a[0]).first().map_or(Null, |c| Int(*c as i64)),
        "unistr" => match &a[0] { Null => Null, c => {
            let (s, mut o) = (chars(c), String::new());
            let mut i = 0;
            while i < s.len() {
                if s[i] != '\\' { o.push(s[i]); i += 1; continue }
                if s.get(i + 1) == Some(&'\\') { o.push('\\'); i += 2; continue }
                let (k, n) = match s.get(i + 1) { Some('u') => (2, 4), Some('U') => (2, 8), Some('+') => (2, 6), _ => (1, 4) };
                let h: String = s.iter().skip(i + k).take(n).collect();
                o.push((h.len() == n).then(|| u32::from_str_radix(&h, 16).ok().and_then(char::from_u32)).flatten().ok_or("invalid Unicode escape")?);
                i += k + n;
            }
            text(o)
        } },
        "acos" => real(f64::acos), "acosh" => real(f64::acosh), "asin" => real(f64::asin), "asinh" => real(f64::asinh), "atan" => real(f64::atan), "atanh" => real(f64::atanh), "cos" => real(f64::cos), "cosh" => real(f64::cosh), "sin" => real(f64::sin), "sinh" => real(f64::sinh), "tan" => real(f64::tan), "tanh" => real(f64::tanh), "degrees" => real(f64::to_degrees), "radians" => real(f64::to_radians), "exp" => real(f64::exp), "sqrt" => real(f64::sqrt),
        "ln" => real(|f| if f <= 0.0 { f64::NAN } else { f.ln() }), "log10" => real(|f| if f <= 0.0 { f64::NAN } else { f.log10() }), "log2" => real(|f| if f <= 0.0 { f64::NAN } else { f.log2() }),
        "log" if a.len() == 1 => real(|f| if f <= 0.0 { f64::NAN } else { f.log10() }),
        "log" => if a.iter().any(|c| matches!(c, Null)) { Null } else { let (b, x) = (to_real(&a[0]), to_real(&a[1])); if b <= 0.0 || b == 1.0 || x <= 0.0 { Null } else { Real(if b == 2.0 { x.log2() } else if b == 10.0 { x.log10() } else { x.ln() / b.ln() }) } },
        "ceil" | "ceiling" | "floor" | "trunc" => match to_num(&a[0]) { Null => Null, Int(i) => Int(i), n => { if let Text(t) = &a[0] { if !read_number(t).1 { return Ok(Null) } } let f = to_real(&n); Real(match name { "floor" => f.floor(), "trunc" => f.trunc(), _ => f.ceil() }) } },
        "atan2" | "mod" | "pow" | "power" => if a.iter().any(|c| matches!(c, Null)) { Null } else { let (x, y) = (to_real(&a[0]), to_real(&a[1])); let r = match name { "atan2" => x.atan2(y), "mod" => x % y, _ => x.powf(y) }; if r.is_nan() { Null } else { Real(r) } },
        "pi" => Real(std::f64::consts::PI),
        _ => match date::call(name, a, w.now()) { Some(c) => c, None => match json::call(name, a, json) { Some(r) => r?, None => return Err(format!("no such function: {name}")) } },
    })
}
fn like_case(p: &str, s: &str, esc: Option<char>) -> bool {
    // swap case so that comparing without regard to ASCII case cannot equate anything new
    let code = |s: &str| s.chars().map(|c| if c.is_ascii_uppercase() { char::from_u32(0xe000 + c as u32).expect("private use") } else { c }).collect::<String>();
    like(code(p).as_bytes(), code(s).as_bytes(), esc.map(|c| if c.is_ascii_uppercase() { char::from_u32(0xe000 + c as u32).expect("private use") } else { c }), false)
}

// ---- aggregates ----

pub fn aggregate(name: &str, n: usize, star: bool) -> Option<Result<Agg, ()>> {
    let ok = |a: Agg, y: bool| Some(if y { Ok(a) } else { Err(()) });
    match name {
        "count" => ok(Agg::Count, star || n <= 1),
        "sum" => ok(Agg::Sum, n == 1 && !star), "total" => ok(Agg::Total, n == 1 && !star), "avg" => ok(Agg::Avg, n == 1 && !star),
        "min" if n <= 1 => ok(Agg::Min, n == 1 && !star), "max" if n <= 1 => ok(Agg::Max, n == 1 && !star),
        "group_concat" => ok(Agg::Concat, (1..=2).contains(&n)), "string_agg" => ok(Agg::Concat, n == 2),
        "json_group_array" => ok(Agg::JsonArray, n == 1), "json_group_object" => ok(Agg::JsonObject, n == 2),
        "median" => ok(Agg::Median, n == 1),
        _ => None,
    }
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Agg { Count, Sum, Total, Avg, Min, Max, Concat, JsonArray, JsonObject, Median }
/// An aggregate being computed.
#[derive(Clone)]
pub struct Acc { kind: Agg, /** floats were added, or integers that do not fit */ is_real: bool, over: bool, n: i64, int: i64, real: f64, err: f64, best: Cell, more: Option<Box<More>> }
#[derive(Clone, Default)]
struct More { text: Option<Vec<u8>>, items: Vec<Cell>, json: Vec<bool>, seen: Option<HashSet<Vec<u8>>> }
impl Acc {
    pub fn new(kind: Agg, distinct: bool) -> Acc { Acc { kind, n: 0, int: 0, over: false, real: 0.0, err: 0.0, is_real: false, best: Null, more: (distinct || matches!(kind, Agg::Concat | Agg::JsonArray | Agg::JsonObject | Agg::Median)).then(|| Box::new(More { seen: distinct.then(HashSet::new), ..More::default() })) } }
    /// Was there anything but NULLs?
    pub fn any(&self) -> bool { self.n > 0 }
    /// Counts a row that has nothing to look at.
    #[inline]
    pub fn tick(&mut self) { self.n += 1 }
    pub fn ticks(&mut self, n: i64) { self.n += n }
    /// Adds a whole number, the same way as `one`.
    #[inline]
    pub fn integer(&mut self, v: i64) -> bool {
        match self.kind {
            Agg::Count => { self.n += 1; false }
            Agg::Sum | Agg::Total | Agg::Avg if !self.is_real => match self.int.checked_add(v) { Some(n) => { self.n += 1; self.int = n; false } None => self.one(&Int(v), Collation::Binary).unwrap_or(false) },
            Agg::Min | Agg::Max => {
                self.n += 1;
                let better = self.n == 1 || match &self.best { Int(b) => if self.kind == Agg::Min { v < *b } else { v > *b }, b => { let o = compare(&Int(v), b, Collation::Binary); if self.kind == Agg::Min { o.is_lt() } else { o.is_gt() } } };
                if better { self.best = Int(v) }
                better
            }
            _ => self.one(&Int(v), Collation::Binary).unwrap_or(false),
        }
    }
    /// Adds many.
    pub fn whole(&mut self, v: &[i64]) {
        match self.kind {
            Agg::Count => self.n += v.len() as i64,
            Agg::Sum | Agg::Total | Agg::Avg if !self.is_real && self.int.unsigned_abs() < 1 << 62 && v.iter().all(|x| x.wrapping_add(1 << 40) as u64 <= 1 << 41) => { self.n += v.len() as i64; self.int += v.iter().sum::<i64>() }
            Agg::Min => if let Some(m) = v.iter().min() { self.n += v.len() as i64 - 1; if self.n == 0 || matches!(self.best, Null) { self.best = Int(*m); self.n += 1 } else { self.integer(*m); } },
            Agg::Max => if let Some(m) = v.iter().max() { self.n += v.len() as i64 - 1; if self.n == 0 || matches!(self.best, Null) { self.best = Int(*m); self.n += 1 } else { self.integer(*m); } },
            _ => for x in v { self.integer(*x); }
        }
    }
    /// Adds one value. Returns whether it is the best so far, for MIN and MAX.
    #[inline]
    pub fn one(&mut self, x: &Cell, coll: Collation) -> Result<bool, String> {
        if self.more.is_some() { return self.add(std::slice::from_ref(x), &[], coll) }
        if matches!(x, Null) { return Ok(false) }
        self.n += 1;
        match self.kind {
            Agg::Count => {}
            Agg::Sum | Agg::Total | Agg::Avg => match x {
                Int(i) if !self.is_real => match self.int.checked_add(*i) { Some(n) => self.int = n, None => { self.start_real(); self.over = true; self.step(*i as f64) } },
                Int(i) => self.step(*i as f64),
                Real(f) => { self.start_real(); self.over = false; self.step(*f) }
                x => { let (v, w) = read_number(&bytes(x)); return self.one(&if w && matches!(x, Text(_)) { v } else { Real(to_real(&v)) }, coll).inspect(|_| self.n -= 1) }
            },
            _ => {
                let better = self.n == 1 || { let o = if let (Int(a), Int(b)) = (x, &self.best) { a.cmp(b) } else { compare(x, &self.best, coll) }; if self.kind == Agg::Min { o.is_lt() } else { o.is_gt() } };
                if better { self.best = x.clone(); return Ok(true) }
            }
        }
        Ok(false)
    }
    fn start_real(&mut self) { if !self.is_real { self.is_real = true; self.real = self.int as f64; self.err = (self.int - self.real as i64) as f64 } }
    /// Adds one row.
    pub fn add(&mut self, a: &[Cell], json: &[bool], coll: Collation) -> Result<bool, String> {
        let Some(x) = a.first() else { self.n += 1; return Ok(false) };
        let Some(m) = &mut self.more else { return self.one(x, coll) };
        if matches!(x, Null) && !matches!(self.kind, Agg::JsonArray | Agg::JsonObject) { return Ok(false) }
        if let Some(s) = &mut m.seen { let mut k = vec![]; hash_key(x, coll, &mut k); if !s.insert(k) { return Ok(false) } }
        match self.kind {
            Agg::Concat => { let sep = a.get(1).map_or(b",".to_vec(), |s| bytes(s).into_owned()); match &mut m.text { Some(t) => { t.extend(sep); t.extend(&bytes(x)[..]) } t => *t = Some(bytes(x).into_owned()) } }
            Agg::JsonArray | Agg::JsonObject | Agg::Median => { m.items.extend(a.iter().cloned()); m.json = json.to_vec() }
            _ => { let more = self.more.take(); let r = self.one(x, coll); self.more = more; return r }
        }
        self.n += 1;
        Ok(false)
    }
    /// Adds with a running correction, as SQLite does.
    fn step(&mut self, x: f64) { let t = self.real + x; if self.real.abs() > x.abs() { self.err += (self.real - t) + x } else { self.err += (x - t) + self.real } self.real = t }
    fn sum(&self) -> f64 { let s = self.real + self.err; if s.is_nan() { self.real } else { s } }
    /// Takes a value out again that was added before, for SUM, TOTAL, AVG and COUNT. What has been a float stays one.
    pub fn undo(&mut self, x: Option<&Cell>) {
        let Some(x) = x else { self.n -= 1; return };
        if matches!(x, Null) { return }
        self.n -= 1;
        if self.kind == Agg::Count { return }
        let x = match x { Int(_) | Real(_) => x.clone(), x => { let (v, w) = read_number(&bytes(x)); if w && matches!(x, Text(_)) { v } else { Real(to_real(&v)) } } };
        match x {
            Int(i) if !self.is_real => match self.int.checked_sub(i) { Some(n) => self.int = n, None => { self.start_real(); self.over = true; self.step(-(i as f64)) } },
            x => self.step(-to_real(&x)),
        }
    }
    pub fn finish(&self) -> Result<Cell, String> {
        let none = More::default();
        let more = self.more.as_deref().unwrap_or(&none);
        Ok(match self.kind {
            Agg::Count => Int(self.n),
            Agg::Sum => if self.n == 0 { Null } else if self.over { return Err("integer overflow".into()) } else if self.is_real { real(self.sum()) } else { Int(self.int) },
            Agg::Total => Real(if self.is_real { self.sum() } else { self.int as f64 }),
            Agg::Avg => if self.n == 0 { Null } else { Real(if self.is_real { self.sum() } else { self.int as f64 } / self.n as f64) },
            Agg::Min | Agg::Max => self.best.clone(),
            Agg::Concat => more.text.as_ref().map_or(Null, |t| Text(t[..].into())),
            Agg::JsonArray => text(json::J::Arr(more.items.iter().map(|c| json::J::of(c, more.json.first() == Some(&true))).collect::<Result<_, _>>()?).show()),
            Agg::JsonObject => text(json::J::Obj(more.items.chunks(2).filter(|c| !matches!(c[0], Null)).map(|c| Ok((string(&c[0]), json::J::of(&c[1], more.json.get(1) == Some(&true))?))).collect::<Result<_, String>>()?).show()),
            Agg::Median => { let mut v: Vec<f64> = more.items.iter().map(to_real).collect(); v.sort_by(f64::total_cmp); if v.is_empty() { Null } else { Real((v[(v.len() - 1) / 2] + v[v.len() / 2]) / 2.0) } }
        })
    }
}
fn real(f: f64) -> Cell { if f.is_nan() { Null } else { Real(f) } }
/// Bytes that are equal for values that compare equal.
pub fn hash_key(c: &Cell, coll: Collation, out: &mut Vec<u8>) {
    match c {
        Null => out.push(0),
        Int(i) => { out.push(1); out.extend(i.to_le_bytes()) }
        Real(f) => match equal_int(*f) { Some(i) => { out.push(1); out.extend(i.to_le_bytes()) } None => { out.push(2); out.extend(f.to_le_bytes()) } },
        Text(t) => { out.push(3); let t: std::borrow::Cow<[u8]> = match coll { Collation::Binary => (&t[..]).into(), Collation::NoCase => t.to_ascii_lowercase().into(), Collation::Rtrim => t[..t.len() - t.iter().rev().take_while(|c| **c == b' ').count()].into() }; out.extend((t.len() as u32).to_le_bytes()); out.extend(&t[..]) }
        Blob(t) => { out.push(4); out.extend((t.len() as u32).to_le_bytes()); out.extend(&t[..]) }
    }
}
