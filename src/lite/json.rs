//! JSON as SQLite's functions see it. Numbers keep their text.
use super::value::*;
use crate::sqlite::Cell;
use crate::stack;

#[derive(Clone, Debug, PartialEq)]
pub enum J { Null, Bool(bool), /** as written */ Num(String), Str(Txt), Arr(Vec<J>), Obj(Vec<(Txt, J)>) }
/// A string, and how it was written between its quotes if not in the plainest way.
#[derive(Clone, Debug)]
pub struct Txt { s: String, raw: Option<Box<str>> }
impl PartialEq for Txt { fn eq(&self, o: &Txt) -> bool { self.s == o.s } }
impl std::ops::Deref for Txt { type Target = str; fn deref(&self) -> &str { &self.s } }
impl From<String> for Txt { fn from(s: String) -> Txt { Txt { s, raw: None } } }
impl Txt { fn show(&self) -> String { match &self.raw { Some(r) => format!("\"{r}\""), None => quoted(&self.s) } } }

pub fn parse(s: &str) -> Option<J> { read(s).ok().map(|x| x.0) }
/// Reads JSON, with JSON5's additions; says whether it had any of those, or else where it went wrong.
fn read(s: &str) -> Result<(J, bool), usize> {
    let mut p = P { b: s.as_bytes(), s, i: 0, five: false, bad: None };
    match p.value(0) {
        Some(v) => { p.space(); if p.i == s.len() { Ok((v, p.five)) } else { Err(p.i) } }
        None => Err(if s.trim_start().is_empty() { 0 } else { p.bad.unwrap_or(p.i) }),
    }
}
struct P<'a> { b: &'a [u8], s: &'a str, i: usize, /** was there something that only JSON5 has? */ five: bool, bad: Option<usize> }
impl P<'_> {
    /// Space, and JSON5's comments.
    fn space(&mut self) {
        loop {
            while matches!(self.b.get(self.i), Some(b' ' | b'\t' | b'\n' | b'\r' | 11 | 12)) { self.five |= matches!(self.b[self.i], 11 | 12); self.i += 1 }
            if !matches!(self.b.get(self.i), Some(b'/')) { return }
            self.five = true;
            if self.s[self.i..].starts_with("/*") { let Some(e) = self.s[self.i + 2..].find("*/") else { return }; self.i += e + 4 } else if self.s[self.i..].starts_with("//") { self.i += self.s[self.i..].find('\n').unwrap_or(self.b.len() - self.i) } else { return }
        }
    }
    fn eat(&mut self, c: u8) -> bool { self.space(); let y = self.b.get(self.i) == Some(&c); self.i += y as usize; y }
    fn value(&mut self, depth: usize) -> Option<J> {
        if depth > 1000 { return None }
        self.space();
        match *self.b.get(self.i)? {
            b'{' => {
                self.i += 1;
                let mut v = vec![];
                loop {
                    if self.eat(b'}') { self.five |= !v.is_empty(); return Some(J::Obj(v)) }
                    let k = if matches!(self.b.get(self.i), Some(b'"' | b'\'')) { self.string()? } else { self.five = true; self.word()?.into() };
                    if !self.eat(b':') { return None }
                    v.push((k, self.value(depth + 1)?));
                    if !self.eat(b',') { return self.eat(b'}').then_some(J::Obj(v)) }
                }
            }
            b'[' => { self.i += 1; let mut v = vec![]; loop { if self.eat(b']') { self.five |= !v.is_empty(); return Some(J::Arr(v)) } v.push(self.value(depth + 1)?); if !self.eat(b',') { return self.eat(b']').then_some(J::Arr(v)) } } }
            b'"' | b'\'' => self.string().map(J::Str),
            b'-' | b'+' | b'0'..=b'9' | b'.' => self.number(),
            _ => {
                let a = self.i;
                let w = self.word()?;
                Some(match &w[..] { "true" => J::Bool(true), "false" => J::Bool(false), "null" => J::Null, _ => {
                    self.five = true;
                    match &w.to_ascii_lowercase()[..] { "nan" | "qnan" | "snan" => J::Null, "infinity" | "inf" => J::Num("9e999".into()), _ => { self.bad = Some(a); return None } }
                } })
            }
        }
    }
    fn word(&mut self) -> Option<String> { let a = self.i; while self.s[self.i..].chars().next().is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '$') { self.i += self.s[self.i..].chars().next()?.len_utf8() } (self.i > a && !self.b[a].is_ascii_digit()).then(|| self.s[a..self.i].into()) }
    fn number(&mut self) -> Option<J> {
        let a = self.i;
        let neg = self.b[a] == b'-';
        if matches!(self.b[a], b'-' | b'+') { self.i += 1; self.five |= !neg }
        let sign = if neg { "-" } else { "" };
        for w in ["infinity", "inf"] { if self.b[self.i..].get(..w.len()).is_some_and(|b| b.eq_ignore_ascii_case(w.as_bytes())) { self.i += w.len(); self.five = true; return Some(J::Num(format!("{sign}9e999"))) } }
        if matches!(self.s.get(self.i..self.i + 2), Some("0x" | "0X")) { self.five = true; let b = self.i + 2; self.i = b; while self.b.get(self.i).is_some_and(u8::is_ascii_hexdigit) { self.i += 1 } return i64::from_str_radix(&self.s[b..self.i], 16).ok().map(|n| J::Num(format!("{sign}{n}"))) }
        let digits = |p: &mut Self| { let a = p.i; while p.b.get(p.i).is_some_and(u8::is_ascii_digit) { p.i += 1 } p.i - a };
        let b = self.i;
        let n = digits(self);
        if n > 1 && self.b[b] == b'0' { self.bad = Some(b + 1); return None }
        let mut t = format!("{sign}{}", if n == 0 { "0" } else { &self.s[b..self.i] });
        let mut m = 0;
        if self.b.get(self.i) == Some(&b'.') { self.i += 1; let c = self.i; m = digits(self); t += "."; t += if m == 0 { "0" } else { &self.s[c..self.i] } }
        if n + m == 0 { self.bad = Some(a); return None }
        self.five |= n == 0 || (m == 0 && self.b[self.i - 1] == b'.');
        if matches!(self.b.get(self.i), Some(b'e' | b'E')) { let c = self.i; self.i += 1; if matches!(self.b.get(self.i), Some(b'-' | b'+')) { self.i += 1 } if digits(self) == 0 { self.bad = Some(c); return None } t += &self.s[c..self.i] }
        Some(J::Num(t))
    }
    fn string(&mut self) -> Option<Txt> {
        let q = self.b[self.i] as char;
        self.five |= q == '\'';
        self.i += 1;
        let (mut o, mut raw, mut plain) = (String::new(), String::new(), true);
        loop {
            let c = self.s[self.i..].chars().next()?;
            self.i += c.len_utf8();
            if c == q { return Some(Txt { s: o, raw: if plain { None } else { Some(raw.into()) } }) }
            if c != '\\' { if c == '\0' { return None } self.five |= (c as u32) < 32; o.push(c); if c == '"' || (c as u32) < 32 { let q = quoted(c.encode_utf8(&mut [0; 4])); raw += &q[1..q.len() - 1] } else { raw.push(c) } continue }
            let e = self.s[self.i..].chars().next()?;
            self.i += e.len_utf8();
            let hex = |p: &mut Self, n: usize| -> Option<u32> { let h = p.s.get(p.i..p.i + n)?; p.i += n; if h.bytes().all(|c| c.is_ascii_hexdigit()) { u32::from_str_radix(h, 16).ok() } else { None } };
            plain = false;
            let from = self.i;
            match e { '\'' => raw.push(e), 'v' => raw += "\\u000b", '0' => raw += "\\u0000", 'x' => { raw += "\\u00"; raw += self.s.get(from..from + 2)? } '\n' | '\r' => {} e => { raw.push('\\'); raw.push(e); if e == 'u' { raw += self.s.get(from..from + 4)? } } }
            self.five |= matches!(e, 'v' | '0' | '\'' | 'x' | '\n' | '\r');
            o.push(match e {
                'n' => '\n', 't' => '\t', 'r' => '\r', 'b' => '\u{8}', 'f' => '\u{c}', 'v' => '\u{b}', '0' => '\0',
                '"' | '\\' | '/' | '\'' => e,
                'x' => char::from_u32(hex(self, 2)?)?,
                '\n' => continue,
                '\r' => { if self.b.get(self.i) == Some(&b'\n') { self.i += 1 } continue }
                'u' => {
                    let a = hex(self, 4)?;
                    if (0xd800..0xdc00).contains(&a) && self.s[self.i..].starts_with("\\u") { let at = self.i; self.i += 2; let b = hex(self, 4)?; if (0xdc00..0xe000).contains(&b) { super::value::push(&mut o, char::from_u32(0x10000 + ((a - 0xd800) << 10) + (b - 0xdc00))?); raw += &self.s[at..self.i]; continue } self.i = at }
                    // half of a pair stays what it is, though it is no character
                    match char::from_u32(a) { Some(c) => super::value::push(&mut o, c), None => o += &super::value::lossless(&[0xe0 | (a >> 12) as u8, 0x80 | (a >> 6 & 63) as u8, 0x80 | (a & 63) as u8]) }
                    continue
                }
                _ => { self.bad = Some(self.i - e.len_utf8()); return None }
            });
        }
    }
}

pub fn quoted(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() { match c { '"' => o += "\\\"", '\\' => o += "\\\\", '\n' => o += "\\n", '\t' => o += "\\t", '\r' => o += "\\r", '\u{8}' => o += "\\b", '\u{c}' => o += "\\f", c if (c as u32) < 32 => o += &format!("\\u{:04x}", c as u32), c => o.push(c) } }
    o + "\""
}
impl J {
    pub fn show(&self) -> String { let mut o = String::new(); self.write(&mut o, None, 0); o }
    pub fn pretty(&self, indent: &str) -> String { let mut o = String::new(); self.write(&mut o, Some(indent), 0); o }
    fn write(&self, o: &mut String, ind: Option<&str>, depth: usize) {
        let line = |o: &mut String, d: usize| if let Some(i) = ind { o.push('\n'); *o += &i.repeat(d) };
        match self {
            J::Null => *o += "null", J::Bool(b) => *o += if *b { "true" } else { "false" }, J::Num(n) => *o += n, J::Str(s) => *o += &s.show(),
            J::Arr(v) => { o.push('['); for (i, x) in v.iter().enumerate() { if i > 0 { o.push(',') } line(o, depth + 1); x.write(o, ind, depth + 1) } if !v.is_empty() { line(o, depth) } o.push(']') }
            J::Obj(v) => { o.push('{'); for (i, (k, x)) in v.iter().enumerate() { if i > 0 { o.push(',') } line(o, depth + 1); *o += &k.show(); o.push(':'); if ind.is_some() { o.push(' ') } x.write(o, ind, depth + 1) } if !v.is_empty() { line(o, depth) } o.push('}') }
        }
    }
    pub fn kind(&self) -> &'static str { match self { J::Null => "null", J::Bool(true) => "true", J::Bool(_) => "false", J::Num(n) => if n.contains(['.', 'e', 'E']) { "real" } else { "integer" }, J::Str(_) => "text", J::Arr(_) => "array", J::Obj(_) => "object" } }
    /// As a value of SQL.
    pub fn cell(&self) -> Cell { match self { J::Null => Null, J::Bool(b) => int(*b), J::Num(n) => read_number(n.as_bytes()).0, J::Str(s) => text(&**s), j => text(j.show()) } }
    /// From an argument, which is JSON already if `json`.
    pub fn of(c: &Cell, json: bool) -> Result<J, String> {
        Ok(match c { Null => J::Null, Int(i) => J::Num(i.to_string()), Real(f) => if f.is_finite() { J::Num(real_text(*f)) } else { J::Num(if *f > 0.0 { "9e999" } else { "-9e999" }.into()) }, Text(_) if json => { let s = string(c); parse(&s).unwrap_or_else(|| J::Str(s.into())) } Text(_) => J::Str(string(c).into()), Blob(_) => return Err("JSON cannot hold BLOB values".into()) })
    }
}

#[derive(Debug, Clone)]
enum Step { Key(String), At(usize), /** from the end; 0 is just past it */ Back(usize) }
fn path(p: &str) -> Result<Vec<Step>, String> {
    let bad = || format!("bad JSON path: '{}'", p.replace('\'', "''"));
    let (mut s, mut v) = (p.strip_prefix('$').ok_or_else(bad)?, vec![]);
    while !s.is_empty() {
        if let Some(r) = s.strip_prefix('.') {
            if let Some(q) = r.strip_prefix('"') { let e = q.find('"').ok_or_else(bad)?; v.push(Step::Key(q[..e].into())); s = &q[e + 1..]; continue }
            let e = r.find(['.', '[']).unwrap_or(r.len());
            if e == 0 { return Err(bad()) }
            v.push(Step::Key(r[..e].into()));
            s = &r[e..];
        } else {
            let r = s.strip_prefix('[').ok_or_else(bad)?;
            let e = r.find(']').ok_or_else(bad)?;
            let t = &r[..e];
            v.push(if let Some(b) = t.strip_prefix('#') { Step::Back(if b.is_empty() { 0 } else { b.strip_prefix('-').and_then(|n| n.parse().ok()).ok_or_else(bad)? }) } else { Step::At(t.parse().map_err(|_| bad())?) });
            s = &r[e + 1..];
        }
    }
    Ok(v)
}
fn get<'j>(mut j: &'j J, p: &[Step]) -> Option<&'j J> {
    for s in p { j = match (s, j) { (Step::Key(k), J::Obj(v)) => &v.iter().find(|x| *x.0 == **k)?.1, (Step::At(i), J::Arr(v)) => v.get(*i)?, (Step::Back(i), J::Arr(v)) => v.get(v.len().checked_sub(*i)?)?, _ => return None } }
    Some(j)
}
/// What json_set (may add and replace), json_insert and json_replace do at a path; `None` removes.
fn edit(j: &mut J, p: &[Step], new: Option<&J>, add: bool, replace: bool) {
    let Some((s, rest)) = p.split_first() else { if let (Some(n), true) = (new, replace) { *j = n.clone() } return };
    // what stands where nothing is yet
    let blank = || match rest.first() { None => J::Null, Some(Step::Key(_)) => J::Obj(vec![]), Some(_) => J::Arr(vec![]) };
    let make = |rest: &[Step]| { let mut x = blank(); edit(&mut x, rest, new, true, true); (rest.is_empty() || x != blank()).then_some(x) };
    match (s, j) {
        (Step::Key(k), J::Obj(v)) => match v.iter().position(|x| *x.0 == **k) {
            Some(i) if rest.is_empty() && new.is_none() => { v.remove(i); }
            Some(i) => edit(&mut v[i].1, rest, new, add, replace),
            None => if add && new.is_some() { if let Some(x) = make(rest) { v.push((k.clone().into(), x)) } },
        },
        (Step::At(_) | Step::Back(_), J::Arr(v)) => {
            let i = match s { Step::At(i) => *i, Step::Back(i) => match v.len().checked_sub(*i) { Some(i) => i, None => return }, _ => return };
            if i < v.len() { if rest.is_empty() && new.is_none() { v.remove(i); } else { edit(&mut v[i], rest, new, add, replace) } } else if i == v.len() && add && new.is_some() { if let Some(x) = make(rest) { v.push(x) } }
        }
        _ => {}
    }
}
fn patch(a: J, b: &J) -> J {
    let J::Obj(new) = b else { return b.clone() };
    let mut v = if let J::Obj(v) = a { v } else { vec![] };
    for (k, x) in new {
        let at = v.iter().position(|y| y.0 == *k);
        match (at, x) { (Some(i), J::Null) => { v.remove(i); } (None, J::Null) => {} (Some(i), x) => { let old = std::mem::replace(&mut v[i].1, J::Null); v[i].1 = patch(old, x) } (None, x) => v.push((k.clone(), patch(J::Null, x))) }
    }
    J::Obj(v)
}
/// Does this function return JSON, which goes into other JSON as such and not as a string?
pub fn makes(name: &str) -> bool { matches!(name, "json" | "json_array" | "json_object" | "json_set" | "json_insert" | "json_replace" | "json_remove" | "json_patch" | "json_group_array" | "json_group_object" | "json_extract" | "->" | "json_quote") }
fn arrow(p: &Cell) -> Result<Vec<Step>, String> { if matches!(p, Text(t) | Blob(t) if t.is_empty()) { return Err("bad JSON path: ''".into()) } match p { Int(i) => Ok(vec![if *i < 0 { Step::Back(i.unsigned_abs() as usize) } else { Step::At(*i as usize) }]), p => { let s = string(p); if s.starts_with('$') { path(&s) } else if let Some(n) = s.strip_prefix('[').and_then(|s| s.strip_suffix(']')).and_then(|s| s.parse().ok()) { Ok(vec![Step::At(n)]) } else { Ok(vec![Step::Key(s)]) } } } }

/// Is it JSON in which one thing is in another many times, or a path as long as that?
fn steep(c: &Cell) -> bool { matches!(c, Text(t) | Blob(t) if t.len() > 50 && (stack::deep_json(t) || t[0] == b'$' && t.iter().filter(|c| matches!(c, b'.' | b'[')).count() > 50)) }
/// An array or object of what an aggregate saw.
pub fn gathered(items: &[Cell], json: &[bool], object: bool) -> Result<Cell, String> {
    if !stack::is_big() && items.iter().any(steep) { return stack::big(|| gathered(items, json, object)) }
    Ok(text(if object { J::Obj(items.chunks(2).filter(|c| !matches!(c[0], Null)).map(|c| Ok((string(&c[0]).into(), J::of(&c[1], json.get(1) == Some(&true))?))).collect::<Result<_, String>>()?) } else { J::Arr(items.iter().map(|c| J::of(c, json.first() == Some(&true))).collect::<Result<_, _>>()?) }.show()))
}

/// `json[i]` tells whether argument `i` is JSON already. `None`: not one of these functions.
pub fn call(name: &str, a: &[Cell], json: &[bool]) -> Option<Result<Cell, String>> {
    if !stack::is_big() && name.as_bytes().iter().any(|c| matches!(c, b'j' | b'>')) && a.iter().any(steep) { return stack::big(|| call(name, a, json)) }
    let doc = |c: &Cell| -> Result<Option<J>, String> { match c { Null => Ok(None), c => parse(&string(c)).map(Some).ok_or("malformed JSON".into()) } };
    let arg = |i: usize| J::of(&a[i], json.get(i) == Some(&true));
    Some((|| Ok(match name {
        "json" => doc(&a[0])?.map_or(Null, |j| text(j.show())),
        "json_pretty" => doc(&a[0])?.map_or(Null, |j| text(j.pretty(&a.get(1).map_or("    ".into(), string)))),
        "json_valid" => {
            let how = match a.get(1) { None => 1, Some(c) => to_int(c) };
            if !(1..=15).contains(&how) { return Err("FLAGS parameter to json_valid() must be between 1 and 15".into()) }
            match &a[0] { Null => Null, Blob(_) if how & 12 > 0 => int(true), c => int(match read(&string(c)) { Ok((_, five)) => how & 2 > 0 || (how & 1 > 0 && !five), Err(_) => false }) }
        }
        "json_error_position" => match &a[0] { Null => Null, c => { let s = string(c); Int(match read(&s) { Ok(_) => 0, Err(i) => s[..i.min(s.len())].chars().count() as i64 + 1 }) } },
        "json_quote" => text(arg(0)?.show()),
        "json_array" => text(J::Arr((0..a.len()).map(arg).collect::<Result<_, _>>()?).show()),
        "json_object" => {
            if a.len() % 2 > 0 { return Err("json_object() requires an even number of arguments".into()) }
            let v = (0..a.len() / 2).map(|i| if matches!(a[2 * i], Text(_)) { Ok((string(&a[2 * i]).into(), arg(2 * i + 1)?)) } else { Err("json_object() labels must be TEXT".to_string()) }).collect::<Result<_, _>>()?;
            text(J::Obj(v).show())
        }
        // for use in other JSON: what is JSON stays that, anything else is the value it stands for
        "\0json_extract" => {
            if a.len() != 2 { return call("json_extract", a, json).unwrap_or(Ok(Null)) }
            let (Some(j), false) = (doc(&a[0])?, matches!(a[1], Null)) else { return Ok(Null) };
            match get(&j, &path(&string(&a[1]))?) { None | Some(J::Null) => Null, Some(j @ (J::Arr(_) | J::Obj(_))) => text(j.show()), Some(J::Str(s)) => text(quoted(s)), Some(j) => text(J::of(&j.cell(), false)?.show()) }
        }
        "json_extract" => {
            if a.len() < 2 { return Ok(Null) }
            let Some(j) = doc(&a[0])? else { return Ok(Null) };
            if a[1..].iter().any(|p| matches!(p, Null)) { return Ok(Null) }
            if a.len() == 2 { return Ok(get(&j, &path(&string(&a[1]))?).map_or(Null, J::cell)) }
            text(J::Arr(a[1..].iter().map(|p| Ok(get(&j, &path(&string(p))?).cloned().unwrap_or(J::Null))).collect::<Result<_, String>>()?).show())
        }
        "->" | "->>" => {
            let Some(j) = doc(&a[0])? else { return Ok(Null) };
            if matches!(a[1], Null) { return Ok(Null) }
            match get(&j, &arrow(&a[1])?) { None => Null, Some(x) => if name == "->" { text(x.show()) } else { x.cell() } }
        }
        "json_type" | "json_array_length" => {
            let Some(j) = doc(&a[0])? else { return Ok(Null) };
            let j = match a.get(1) { None => &j, Some(Null) => return Ok(Null), Some(p) => match get(&j, &path(&string(p))?) { Some(j) => j, None => return Ok(Null) } };
            if name == "json_type" { text(j.kind()) } else { Int(if let J::Arr(v) = j { v.len() as i64 } else { 0 }) }
        }
        "json_set" | "json_insert" | "json_replace" => {
            if a.len() % 2 == 0 { return Err(format!("{name}() needs an odd number of arguments")) }
            let Some(mut j) = doc(&a[0])? else { return Ok(Null) };
            for i in (1..a.len()).step_by(2) { if matches!(a[i], Null) { return Ok(Null) } edit(&mut j, &path(&string(&a[i]))?, Some(&arg(i + 1)?), name != "json_replace", name != "json_insert") }
            text(j.show())
        }
        "json_remove" => {
            let Some(mut j) = doc(&a[0])? else { return Ok(Null) };
            for p in &a[1..] { if matches!(p, Null) { return Ok(Null) } let p = path(&string(p))?; if p.is_empty() { return Ok(Null) } edit(&mut j, &p, None, false, false) }
            text(j.show())
        }
        "json_patch" => match (doc(&a[0])?, doc(&a[1])?) { (Some(x), Some(y)) => text(patch(x, &y).show()), _ => Null },
        _ => return Err(String::new()),
    }))()).filter(|r| !matches!(r, Err(e) if e.is_empty()))
}

/// The rows of json_each or json_tree: key, value, type, atom, id, parent, fullkey, path.
pub fn rows(a: &[Cell], tree: bool) -> Result<Vec<Vec<Cell>>, String> {
    if !stack::is_big() && a.iter().any(steep) { return stack::big(|| rows(a, tree)) }
    let (Some(d), p) = (a.first(), a.get(1)) else { return Ok(vec![]) };
    if matches!(d, Null) || matches!(p, Some(Null)) { return Ok(vec![]) }
    let j = parse(&string(d)).ok_or("malformed JSON")?;
    let at = p.map_or("$".into(), string);
    let steps = path(&at)?;
    let Some(x) = get(&j, &steps) else { return Ok(vec![]) };
    let mut out = vec![];
    // SQLite numbers the parts by where they are in its binary form of the JSON
    fn body(j: &J) -> i64 { match j { J::Null | J::Bool(_) => 0, J::Num(n) => n.len() as i64, J::Str(_) => j.show().len() as i64 - 2, J::Arr(v) => v.iter().map(size).sum(), J::Obj(v) => v.iter().map(|(k, x)| name(k) + size(x)).sum() } }
    fn head(n: i64) -> i64 { match n { ..=11 => 1, ..=0xff => 2, ..=0xffff => 3, _ => 5 } }
    fn size(j: &J) -> i64 { let b = body(j); b + head(b) }
    fn name(k: &Txt) -> i64 { size(&J::Str(k.clone())) }
    fn key(k: &Txt) -> String { let k = k.raw.as_deref().unwrap_or(k); if k.chars().all(|c| c.is_ascii_alphanumeric()) && k.starts_with(|c: char| c.is_ascii_alphabetic()) { format!(".{k}") } else { format!(".\"{k}\"") } }
    struct Walk { deep: bool, out: Vec<Vec<Cell>> }
    /// `id` is where the part starts, with its name, and `at` where its value does.
    #[allow(clippy::too_many_arguments)]
    fn walk(w: &mut Walk, j: &J, k: Cell, full: String, up: &str, parent: Option<i64>, (id, at): (i64, i64), show: bool) {
        let leaf = !matches!(j, J::Arr(_) | J::Obj(_));
        if show { w.out.push(vec![k, j.cell(), text(j.kind()), if leaf { j.cell() } else { Null }, Int(id), parent.filter(|_| w.deep).map_or(Null, Int), text(&full), text(up)]) }
        if !w.deep && show { return }
        let mut at = at + head(body(j));
        match j {
            J::Arr(v) => for (i, x) in v.iter().enumerate() { walk(w, x, Int(i as i64), format!("{full}[{i}]"), &full, Some(id), (at, at), true); at += size(x) },
            J::Obj(v) => for (n, x) in v { let (a, b) = (at, at + name(n)); walk(w, x, text(&**n), format!("{full}{}", key(n)), &full, Some(id), (a, b), true); at = b + size(x) },
            _ => {}
        }
    }
    let (mut id, mut start, mut here) = (0, 0, &j);
    for s in &steps {
        start += head(body(here));
        match (here, s) {
            (J::Obj(v), Step::Key(k)) => for (n, x) in v { id = start; start += name(n); if **n == **k { here = x; break } start += size(x) },
            (J::Arr(v), s) => { let i = match s { Step::At(i) => *i, Step::Back(i) => v.len() - *i, _ => 0 }; for y in v.iter().take(i) { start += size(y) } id = start; if let Some(y) = v.get(i) { here = y } }
            _ => {}
        }
    }
    let k = match steps.last() { Some(Step::Key(k)) => text(k), Some(Step::At(i)) => Int(*i as i64), _ => Null };
    let up = match steps.last() { None => "$".to_string(), Some(_) => at[..at.rfind(['.', '[']).unwrap_or(1)].to_string() };
    let scalar = !matches!(x, J::Arr(_) | J::Obj(_));
    let mut w = Walk { deep: tree, out: vec![] };
    walk(&mut w, x, k, at.clone(), &up, None, (id, start), tree || scalar);
    out.append(&mut w.out);
    Ok(out)
}
