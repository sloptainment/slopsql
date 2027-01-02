//! SQLite's varints and records, and the order of values in its indexes.
use super::{corrupt, Res};
use std::cmp::Ordering;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Cell { Null, Int(i64), Real(f64), /** not checked to be UTF-8, just as SQLite does not */ Text(Rc<[u8]>), Blob(Rc<[u8]>) }
use Cell::*;

/// How text is compared in an index column.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Collation { Binary, NoCase, Rtrim }
/// One column of an index key.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Part { pub collation: Collation, pub desc: bool }
impl Default for Part { fn default() -> Self { Part { collation: Collation::Binary, desc: false } } }

/// The number at the start of `b` and how many bytes it takes.
pub fn varint(b: &[u8]) -> Res<(u64, usize)> {
    let mut v = 0u64;
    for i in 0..9 {
        let Some(&c) = b.get(i) else { return corrupt("a number runs past its page") };
        if i == 8 { return Ok((v << 8 | c as u64, 9)) }
        v = v << 7 | (c & 127) as u64;
        if c < 128 { return Ok((v, i + 1)) }
    }
    unreachable!()
}
/// Writes a number to the start of `out`, and returns how many bytes it took.
#[inline]
pub fn put_varint(v: u64, out: &mut [u8]) -> usize {
    if v < 128 { out[0] = v as u8; return 1 }
    if v >> 56 != 0 {
        for (i, o) in out[..8].iter_mut().enumerate() { *o = (v >> (57 - 7 * i) & 127) as u8 | 128 }
        out[8] = v as u8;
        return 9;
    }
    let n = (64 - v.leading_zeros()).div_ceil(7) as usize;
    for (i, o) in out[..n].iter_mut().enumerate() { let k = n - 1 - i; *o = (v >> (7 * k) & 127) as u8 | if k > 0 { 128 } else { 0 } }
    n
}
fn varint_len(v: u64) -> usize { if v < 128 { 1 } else if v >> 56 != 0 { 9 } else { (64 - v.leading_zeros()).div_ceil(7) as usize } }

/// Reads all columns of a record.
pub fn decode(b: &[u8]) -> Res<Vec<Cell>> {
    let (head, mut i) = varint(b)?;
    let head = head as usize;
    if head > b.len() || head < i { return corrupt("a record's header is longer than the record") }
    let (mut at, mut out) = (head, vec![]);
    while i < head {
        let (t, n) = varint(&b[i..head])?;
        i += n;
        let len = size(t);
        let Some(d) = (at as u64).checked_add(len).filter(|e| *e <= b.len() as u64).map(|e| &b[at..e as usize]) else { return corrupt("a value runs past its record") };
        at += len as usize;
        out.push(match t {
            0 => Null,
            1..=6 => Int(d.iter().skip(1).fold(d[0] as i8 as i64, |v, c| v << 8 | *c as i64)),
            // SQLite never stores NaN and reads it as NULL
            7 => { let f = f64::from_be_bytes(d.try_into().expect("8 bytes")); if f.is_nan() { Null } else { Real(f) } }
            8 | 9 => Int(t as i64 - 8),
            10 | 11 => return corrupt("a value has a reserved type"),
            t if t % 2 == 0 => Blob(d.into()),
            _ => Text(d.into()),
        });
    }
    Ok(out)
}
#[inline(always)]
fn int(d: &[u8]) -> i64 {
    match *d { [a] => a as i8 as i64, [a, b] => i16::from_be_bytes([a, b]) as i64, [a, b, c] => (i32::from_be_bytes([a, b, c, 0]) >> 8) as i64, [a, b, c, d] => i32::from_be_bytes([a, b, c, d]) as i64, _ => d.iter().skip(1).fold(d[0] as i8 as i64, |v, c| v << 8 | *c as i64) }
}
/// Reads one value.
#[inline]
pub fn value(t: u64, d: &[u8]) -> Cell {
    match t {
        0 | 10 | 11 => Null,
        1..=6 => Int(int(d)),
        7 => { let f = f64::from_be_bytes(d.try_into().expect("8 bytes")); if f.is_nan() { Null } else { Real(f) } }
        8 | 9 => Int(t as i64 - 8),
        t if t % 2 == 0 => Blob(d.into()),
        _ => Text(d.into()),
    }
}
/// Hands over the type and bytes of each column until `f` says `false`.
#[inline]
pub fn columns(b: &[u8], mut f: impl FnMut(usize, u64, &[u8]) -> bool) -> Res<()> {
    let small = |b: &[u8]| -> Res<(u64, usize)> { match b.first() { Some(c) if *c < 128 => Ok((*c as u64, 1)), _ => varint(b) } };
    let (head, mut i) = small(b)?;
    let head = head as usize;
    if head > b.len() || head < i { return corrupt("a record's header is longer than the record") }
    let (mut at, mut n) = (head, 0);
    while i < head {
        let (t, k) = small(&b[i..head])?;
        i += k;
        let Some(d) = (at as u64).checked_add(size(t)).filter(|e| *e <= b.len() as u64).map(|e| &b[at..e as usize]) else { return corrupt("a value runs past its record") };
        at += d.len();
        if !f(n, t, d) { return Ok(()) }
        n += 1;
    }
    Ok(())
}
/// Finds the first columns of a record, as many as `out` has room for: for each its type and where
/// it is. Returns how many are there.
#[inline(always)]
pub fn layout(b: &[u8], out: &mut [(u64, u32)]) -> Res<usize> {
    let (head, mut i) = match b.first() { Some(c) if *c < 128 => (*c as usize, 1), _ => { let (h, k) = varint(b)?; (h as usize, k) } };
    if head > b.len() || head < i { return corrupt("a record's header is longer than the record") }
    let (mut at, mut n) = (head, 0);
    for o in out {
        if i >= head { break }
        let c = b[i];
        let t = if c < 128 { i += 1; c as u64 } else { let (t, k) = varint(&b[i..head])?; i += k; t };
        *o = (t, at as u32);
        at += length(t);
        n += 1;
    }
    if at > b.len() { return corrupt("a value runs past its record") }
    Ok(n)
}
const SIZES: [u8; 12] = [0, 1, 2, 3, 4, 6, 8, 8, 0, 0, 0, 0];
#[inline(always)]
fn length(t: u64) -> usize { if t < 12 { SIZES[t as usize] as usize } else { ((t - 12) / 2).min(u32::MAX as u64) as usize } }
/// The bytes of a column found by `layout`.
#[inline(always)]
pub fn body(b: &[u8], (t, at): (u64, u32)) -> &[u8] { &b[at as usize..at as usize + length(t)] }
/// The integer in a column, if it is one.
#[inline(always)]
pub fn whole_number(t: u64, d: &[u8]) -> Option<i64> { match t { 1..=6 => Some(int(d)), 8 | 9 => Some(t as i64 - 8), _ => None } }

/// Compares the first columns of a record with a key.
pub fn compare_start(b: &[u8], key: &[Cell], parts: &[Part]) -> Res<Ordering> {
    let (mut o, mut n) = (Ordering::Equal, 0);
    if key.is_empty() { return Ok(o) }
    columns(b, |i, t, d| {
        let p = parts.get(i).copied().unwrap_or_default();
        o = match (t, &key[i]) {
            (1..=6 | 8 | 9, Int(y)) => { if t > 7 { (t as i64 - 8).cmp(y) } else { int(d).cmp(y) } }
            (13.., Text(y)) if t % 2 == 1 && p.collation == Collation::Binary => d.cmp(y),
            (_, k) => compare(&value(t, d), k, p.collation),
        };
        if p.desc { o = o.reverse() }
        n += 1;
        o.is_eq() && n < key.len()
    })?;
    Ok(if o.is_eq() && n < key.len() { Ordering::Less } else { o })
}
fn size(t: u64) -> u64 { match t { 0 | 8..=11 => 0, 1..=4 => t, 5 => 6, 6 | 7 => 8, t => (t - 12) / 2 } }

/// The type of a value in a record, and how many bytes it takes there.
#[inline]
fn kind(c: &Cell, old: bool) -> (u64, usize) {
    match c {
        Null => (0, 0),
        Int(i) => match *i {
            0 | 1 if !old => (8 + *i as u64, 0),
            -0x80..=0x7f => (1, 1), -0x8000..=0x7fff => (2, 2), -0x80_0000..=0x7f_ffff => (3, 3), -0x8000_0000..=0x7fff_ffff => (4, 4),
            -0x8000_0000_0000..=0x7fff_ffff_ffff => (5, 6), _ => (6, 8),
        },
        Real(_) => (7, 8),
        Text(s) => (13 + 2 * s.len() as u64, s.len()),
        Blob(b) => (12 + 2 * b.len() as u64, b.len()),
    }
}
/// Writes a record. `old` is for schema formats below 4, which have no 0 and 1 without a body.
pub fn encode(v: &[Cell], old: bool) -> Vec<u8> { let mut o = vec![]; encode_into(v.iter(), old, &mut o); o }
/// The same, after what is in `out`.
#[inline]
pub fn encode_into<'c>(v: impl Iterator<Item = &'c Cell> + Clone, old: bool, out: &mut Vec<u8>) {
    // mostly every type takes one byte, and there are not too many
    let (at, mut n, mut size, mut short) = (out.len(), 0, 0, true);
    let mut types = [0u8; 64];
    for c in v.clone() { let (t, k) = kind(c, old); if t > 127 || n > 62 { short = false; break } types[n] = t as u8; n += 1; size += k }
    if short {
        out.resize(at + 1 + n + size + 8, 0);
        let b = &mut out[at..];
        b[0] = n as u8 + 1;
        b[1..=n].copy_from_slice(&types[..n]);
        let mut i = n + 1;
        for (c, t) in v.zip(&types) {
            match c {
                Null => {}
                // what is past the end of a number is written over, or cut off at the end
                Int(x) => { let k = SIZES[*t as usize] as usize; if k > 0 { b[i..i + 8].copy_from_slice(&(x << (64 - 8 * k)).to_be_bytes()); i += k } }
                Real(f) => { b[i..i + 8].copy_from_slice(&f.to_be_bytes()); i += 8 }
                Text(s) | Blob(s) => { b[i..i + s.len()].copy_from_slice(s); i += s.len() }
            }
        }
        out.truncate(at + 1 + n + size);
        return;
    }
    let (mut head, mut body) = (0, 0);
    for c in v.clone() { let (t, n) = kind(c, old); head += varint_len(t); body += n }
    let mut i = start(head, body, out);
    for c in v {
        let (t, n) = kind(c, old);
        i += put_varint(t, &mut out[i..]);
        match c { Null => {} Int(x) => out.extend_from_slice(&x.to_be_bytes()[8 - n..]), Real(f) => out.extend_from_slice(&f.to_be_bytes()), Text(s) | Blob(s) => out.extend_from_slice(s) }
    }
}
/// Makes room for a header whose types take `head` bytes, and returns where they go.
#[inline]
fn start(head: usize, body: usize, out: &mut Vec<u8>) -> usize {
    // the header's length counts itself
    let head = if head < 127 { head + 1 } else { (1..10).map(|n| head + n).find(|h| varint_len(*h as u64) == *h - head).expect("some length fits") };
    let at = out.len();
    out.reserve(head + body);
    out.resize(at + head, 0);
    at + put_varint(head as u64, &mut out[at..])
}
/// The bytes of a number in a record, if they take as much room there as what has this type.
#[inline]
pub fn same_room(c: &Cell, t: u64, old: bool) -> Option<([u8; 8], usize)> {
    let (k, n) = kind(c, old);
    if k != t || n == 0 { return None }
    let mut b = [0; 8];
    match c { Int(x) => b[..n].copy_from_slice(&x.to_be_bytes()[8 - n..]), Real(f) => b = f.to_be_bytes(), _ => return None }
    Some((b, n))
}
/// What a column of a new record is made of.
pub enum From<'c> { Column(usize), Value(&'c Cell) }
/// Writes a record with columns of another one and values.
pub fn compose<'c>(b: &[u8], lay: &[(u64, u32)], of: impl Iterator<Item = From<'c>> + Clone, old: bool, out: &mut Vec<u8>) {
    let (mut head, mut size) = (0, 0);
    for f in of.clone() { let (t, n) = match f { From::Column(i) => lay.get(i).map_or((0, 0), |l| (l.0, length(l.0))), From::Value(c) => kind(c, old) }; head += varint_len(t); size += n }
    let mut at = start(head, size, out);
    for f in of {
        match f {
            From::Column(i) => if let Some(l) = lay.get(i) { at += put_varint(l.0, &mut out[at..]); out.extend_from_slice(body(b, *l)) } else { at += put_varint(0, &mut out[at..]) },
            From::Value(c) => { let (t, n) = kind(c, old); at += put_varint(t, &mut out[at..]); match c { Null => {} Int(x) => out.extend_from_slice(&x.to_be_bytes()[8 - n..]), Real(f) => out.extend_from_slice(&f.to_be_bytes()), Text(s) | Blob(s) => out.extend_from_slice(s) } }
        }
    }
}
/// The type of a column and where it begins.
#[inline]
pub fn find_column(b: &[u8], col: usize) -> Res<Option<(u64, usize)>> {
    let (head, mut i) = match b.first() { Some(c) if *c < 128 => (*c as usize, 1), _ => { let (h, k) = varint(b)?; (h as usize, k) } };
    let mut at = head;
    for c in 0.. {
        if i >= head || i >= b.len() { return Ok(None) }
        let t = if b[i] < 128 { i += 1; b[i - 1] as u64 } else { let (t, k) = varint(&b[i..])?; i += k; t };
        if c == col { return if at + length(t) > b.len() { corrupt("a value runs past its record") } else { Ok(Some((t, at))) } }
        at += length(t);
    }
    Ok(None)
}
/// Writes a record made of the row id, where a run is `None`, and of columns from one to another of a
/// record. `false` if that is not a simple one; `lay` is from `layout`, for all of its columns.
#[inline]
pub fn copy_runs(b: &[u8], lay: &[(u64, u32)], runs: &[Option<(usize, usize)>], id: i64, out: &mut Vec<u8>) -> bool {
    // is every type one byte?
    if b.first().is_none_or(|h| *h as usize != lay.len() + 1) || lay.len() > 120 { return false }
    let rowid = Int(id);
    let (t, k) = kind(&rowid, false);
    let end = |i: usize| lay[i].1 as usize + length(lay[i].0);
    let (mut head, mut size) = (1, 0);
    for r in runs { match r { None => { head += 1; size += k } Some((x, y)) => { head += y - x; size += end(y - 1) - lay[*x].1 as usize } } }
    if head > 127 { return false }
    let at = out.len();
    out.resize(at + head + size, 0);
    let o = &mut out[at..];
    o[0] = head as u8;
    let (mut h, mut p) = (1, head);
    for r in runs {
        match r {
            None => { o[h] = t as u8; h += 1; o[p..p + k].copy_from_slice(&id.to_be_bytes()[8 - k..]); p += k }
            Some((x, y)) => {
                o[h..h + y - x].copy_from_slice(&b[1 + x..1 + y]);
                h += y - x;
                let d = &b[lay[*x].1 as usize..end(y - 1)];
                o[p..p + d.len()].copy_from_slice(d);
                p += d.len();
            }
        }
    }
    true
}
/// Writes a record that is another but for some columns. `lay` is from `layout`, for all of them.
pub fn patch<'c>(b: &[u8], lay: &[(u64, u32)], new: impl Fn(usize) -> Option<&'c Cell>, old: bool, out: &mut Vec<u8>) {
    let (mut head, mut size) = (0, 0);
    for (i, l) in lay.iter().enumerate() { let (t, n) = match new(i) { Some(c) => kind(c, old), None => (l.0, length(l.0)) }; head += varint_len(t); size += n }
    let mut at = start(head, size, out);
    for (i, l) in lay.iter().enumerate() {
        match new(i) {
            Some(c) => { let (t, n) = kind(c, old); at += put_varint(t, &mut out[at..]); match c { Null => {} Int(x) => out.extend_from_slice(&x.to_be_bytes()[8 - n..]), Real(f) => out.extend_from_slice(&f.to_be_bytes()), Text(s) | Blob(s) => out.extend_from_slice(s) } }
            None => { at += put_varint(l.0, &mut out[at..]); out.extend_from_slice(body(b, *l)) }
        }
    }
}

/// A number that sorts like the value: if it is smaller than another's, so is the value. Equal
/// numbers say nothing.
#[inline]
pub fn hint(c: &Cell, p: Part) -> u64 {
    let n = match c { Null => 0, Int(i) => number(*i as f64), Real(f) => number(*f), Text(t) => word(t, 2, p.collation), Blob(b) => word(b, 3, Collation::Binary) };
    if p.desc { !n } else { n }
}
/// Are two values equal if this is so for both and their hints are equal?
pub fn exact(c: &Cell) -> bool { match c { Null => true, Int(i) => i.unsigned_abs() <= 1 << 50, Text(t) => t.len() < 8 && !t.iter().any(|c| *c <= b' '), _ => false } }
#[inline]
fn number(f: f64) -> u64 { let b = (f + 0.0).to_bits(); (if b >> 63 == 1 { !b } else { b | 1 << 63 }) >> 2 | 1 << 62 }
fn word(t: &[u8], class: u64, c: Collation) -> u64 {
    // a space may be one of those at the end, which do not count; so nothing from the first on does here
    let t = if c == Collation::Rtrim { &t[..t.iter().take(8).position(|c| *c <= b' ').unwrap_or(t.len())] } else { t };
    let mut w = [0; 8];
    let n = t.len().min(8);
    w[..n].copy_from_slice(&t[..n]);
    if c == Collation::NoCase { w.make_ascii_lowercase() }
    u64::from_be_bytes(w) >> 2 | class << 62
}
const LOW: u32 = 29;
const MOST: u64 = (1 << LOW) - 1;
const HALF: f64 = (1u64 << 31) as f64;
/// What a second column adds to the number for a key: up to `MOST - 1`.
#[inline]
fn second(c: &Cell, p: Part) -> u64 {
    let num = |n: i64| (n.clamp(-(1 << 26), 1 << 28) + (1 << 26) + 1) as u64;
    let text = |t: &[u8], class: u64, c| (((3 + class) << 27 >> 1) + (word(t, 0, c) >> 36)).min(MOST - 1);
    let n = match c { Null => 0, Int(i) => num(*i), Real(f) => num(f.floor() as i64), Text(t) => text(t, 3, p.collation), Blob(b) => text(b, 4, Collation::Binary) };
    if p.desc { MOST - 1 - n } else { n }
}
/// A number for an index key that sorts like it, from its first column and, if that is a whole number
/// that is not too big or NULL, from its second: with `low` from `second`.
#[inline]
fn join(first: &Cell, desc: bool, low: u64) -> Option<u64> {
    let whole = match first { Null => 0, Int(i) if i.unsigned_abs() < 1 << 31 => (((i + (1 << 31)) as u64) << LOW) + (5 << 60), Real(f) if f.abs() < HALF && f.fract() == 0.0 => (((*f as i64 + (1 << 31)) as u64) << LOW) + (5 << 60), _ => return None };
    // the region for small numbers is in the middle; 2^60 + 2^61 begins the one above
    Some(if desc { !(whole + (MOST - 1 - low)) } else { whole + low })
}
#[inline]
fn alone(first: &Cell, p: Part) -> u64 {
    let n = match first {
        Int(_) | Real(_) => {
            let f = if let Real(f) = first { *f } else if let Int(i) = first { *i as f64 } else { 0.0 };
            (if f >= HALF { ((number(f) & !(1 << 62)) >> 2) + (3 << 60) } else if f <= -HALF { (number(f) & !(1 << 62)) >> 2 } else { (((f.floor() as i64 + (1 << 31)) as u64) << LOW | MOST) + (1 << 60) }) | 1 << 62
        }
        c => hint(c, Part { desc: false, ..p }),
    };
    if p.desc { !n } else { n }
}
fn two(parts: &[Part]) -> (Part, Part, bool) { (parts.first().copied().unwrap_or_default(), parts.get(1).copied().unwrap_or_default(), parts.len() <= 32) }
/// The number for a key.
#[inline]
pub fn mark(key: &[Cell], parts: &[Part]) -> u64 {
    let (p, q, near) = two(parts);
    let Some(a) = key.first() else { return 0 };
    join(a, p.desc, match key.get(1) { Some(b) if near => second(b, q), _ => 0 }).unwrap_or_else(|| alone(a, p))
}
/// The same for the first two columns something is sorted by.
#[inline]
pub fn sort_mark(a: &Cell, p: Part, b: Option<(&Cell, Part)>) -> u64 { join(a, p.desc, b.map_or(0, |(b, q)| second(b, q))).unwrap_or_else(|| alone(a, p)) }
/// The lowest and highest number of keys that start with `key`, and whether no others have such numbers.
#[inline]
pub fn marks(key: &[Cell], parts: &[Part]) -> (u64, u64, bool) {
    let (p, _, near) = two(parts);
    if let [a] = key { if let (Some(x), Some(y)) = (join(a, p.desc, 0), join(a, p.desc, MOST - 1)) { return (x, y, near) } }
    let m = mark(key, parts);
    (m, m, false)
}
/// The number for a key as a record. `cut`: the record goes on elsewhere.
pub fn record_mark(b: &[u8], cut: bool, parts: &[Part]) -> Res<u64> {
    let (p, q, near) = two(parts);
    let (head, k) = varint(b)?;
    let none = |p: Part| join(&Null, p.desc, 0).unwrap_or(0);
    if head as usize <= k { return Ok(none(p)) }
    let (t, k2) = varint(&b[k.min(b.len())..])?;
    let n = size(t) as usize;
    let Some(d) = b.get(head as usize..) else { return corrupt("a record's header is longer than the record") };
    if n > d.len() && !(cut && t >= 12) { return corrupt("a value runs past its record") }
    if t >= 12 { let d = &d[..n.min(d.len())]; let n = if t % 2 == 0 { word(d, 3, Collation::Binary) } else { word(d, 2, p.collation) }; return Ok(if p.desc { !n } else { n }) }
    let first = value(t, &d[..n]);
    let (at, d) = (k + k2, &d[n..]);
    if !near || at >= head as usize { return Ok(join(&first, p.desc, 0).unwrap_or_else(|| alone(&first, p))) }
    let (t, _) = varint(&b[at..])?;
    let n = size(t) as usize;
    if n > d.len() && !(cut && t >= 12) { return corrupt("a value runs past its record") }
    let x = match t { t if t >= 12 => { let d = &d[..n.min(d.len()).min(16)]; if t % 2 == 0 { Blob(d.into()) } else { Text(d.into()) } } t => value(t, &d[..n]) };
    Ok(join(&first, p.desc, second(&x, q)).unwrap_or_else(|| alone(&first, p)))
}

/// Compares an integer with a float exactly.
fn mixed(i: i64, f: f64) -> Ordering {
    if f >= 9223372036854775808.0 { return Ordering::Less }
    if f < -9223372036854775808.0 { return Ordering::Greater }
    i.cmp(&(f as i64)).then_with(|| 0.0f64.partial_cmp(&f.fract()).expect("not NaN"))
}
/// NULL, then numbers, then text, then blobs.
pub fn compare(a: &Cell, b: &Cell, c: Collation) -> Ordering {
    let class = |x: &Cell| match x { Null => 0, Int(_) | Real(_) => 1, Text(_) => 2, Blob(_) => 3 };
    match (a, b) {
        (Int(x), Int(y)) => x.cmp(y),
        (Real(x), Real(y)) => x.partial_cmp(y).unwrap_or(Ordering::Equal),
        (Int(x), Real(y)) => mixed(*x, *y),
        (Real(x), Int(y)) => mixed(*y, *x).reverse(),
        (Text(x), Text(y)) => match c {
            Collation::Binary => x.cmp(y),
            Collation::NoCase => x.iter().map(u8::to_ascii_lowercase).cmp(y.iter().map(u8::to_ascii_lowercase)),
            Collation::Rtrim => { let cut = |s: &[u8]| s.len() - s.iter().rev().take_while(|c| **c == b' ').count(); x[..cut(x)].cmp(&y[..cut(y)]) }
        },
        (Blob(x), Blob(y)) => x.cmp(y),
        _ => class(a).cmp(&class(b)),
    }
}
/// Order of two index keys; columns without a `Part`, such as the row id, compare plainly.
pub fn compare_keys(a: &[Cell], b: &[Cell], parts: &[Part]) -> Ordering {
    for (i, (x, y)) in a.iter().zip(b).enumerate() {
        let p = parts.get(i).copied().unwrap_or_default();
        let o = compare(x, y, p.collation);
        if o.is_ne() { return if p.desc { o.reverse() } else { o } }
    }
    a.len().cmp(&b.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn varints_and_records_come_back() {
        for s in 0..64 {
            for v in [1u64 << s, (1u64 << s) - 1, !0 >> s, !0 << s] {
                let mut b = [0; 9];
                let n = put_varint(v, &mut b);
                assert_eq!((varint(&b).unwrap(), varint_len(v)), ((v, n), n), "{v}");
                let c = vec![Int(v as i64), Null, Text(vec![b'x'; s].into()), Blob(vec![7; 2 * s].into()), Real(v as f64), Int(-(v as i64 >> 1))];
                for old in [false, true] { assert_eq!(decode(&encode(&c, old)).unwrap(), c) }
            }
        }
        let wide = vec![Int(5); 300];
        assert_eq!(decode(&encode(&wide, false)).unwrap(), wide);
        assert!(varint(&[255; 4]).is_err() && decode(&[9, 1]).is_err() && decode(&[2, 13 + 20]).is_err() && decode(&[]).is_err());
    }
    #[test]
    fn hints_sort_like_values() {
        let t = |s: &str| Text(s.as_bytes().into());
        let mut v = vec![Null, t(""), t("a"), t("A"), t("a  "), t("a b"), t("abcdefgh"), t("abcdefghi"), t("ABCDEFGH z"), t("é"), Blob(vec![].into()), Blob(vec![0].into()), Blob(vec![255; 9].into()), Real(-0.0), Real(f64::INFINITY), Real(f64::NEG_INFINITY)];
        for s in 0..64 { for d in [-1i64, 0, 1] { let i = (1i64 << s).wrapping_add(d); v.extend([Int(i), Int(i.wrapping_neg()), Real(i as f64), Real(i as f64 * 1.5), Real(1.0 / (i as f64 + 0.5))]) } }
        for collation in [Collation::Binary, Collation::NoCase, Collation::Rtrim] { for desc in [false, true] {
            let p = Part { collation, desc };
            for a in &v {
                for b in &v { let (x, y) = (hint(a, p), hint(b, p)); let o = compare_keys(std::slice::from_ref(a), std::slice::from_ref(b), &[p]); assert!(if x == y { !(exact(a) && exact(b)) || o.is_eq() } else { x.cmp(&y) == o }, "{a:?} {b:?} {p:?}") }
            }
        } }
    }
    #[test]
    fn marks_sort_like_keys() {
        let t = |s: &str| Text(s.as_bytes().into());
        let mut v = vec![Null, t(""), t("a"), t("A "), t("a  "), t("abcdefghi"), Blob(vec![].into()), Blob(vec![255; 9].into()), Real(-0.0), Real(0.5), Real(-0.5), Real(f64::INFINITY), Real(f64::NEG_INFINITY)];
        for s in [0, 1, 7, 26, 28, 30, 31, 32, 52, 62, 63] { for d in [-1i64, 0, 1] { let i = (1i64 << s).wrapping_add(d); v.extend([Int(i), Int(i.wrapping_neg()), Real(i as f64), Real(i as f64 + 0.5), Real(-i as f64 - 0.5)]) } }
        let keys: Vec<Vec<Cell>> = v.iter().flat_map(|a| v.iter().map(|b| vec![a.clone(), b.clone()])).collect();
        for collation in [Collation::Binary, Collation::NoCase, Collation::Rtrim] { for desc in 0..4 {
            let parts = [Part { collation, desc: desc & 1 > 0 }, Part { collation, desc: desc & 2 > 0 }];
            let mut k: Vec<(&Vec<Cell>, u64)> = keys.iter().map(|k| (k, mark(k, &parts))).collect();
            for (k, m) in &k { assert_eq!(record_mark(&encode(k, false), false, &parts).unwrap(), *m, "{k:?}") }
            k.sort_by(|a, b| compare_keys(a.0, b.0, &parts));
            for w in k.windows(2) { assert!(w[0].1 <= w[1].1 || compare_keys(w[0].0, w[1].0, &parts).is_eq(), "{w:?} {parts:?}") }
            for a in &v {
                let (x, y, sure) = marks(std::slice::from_ref(a), &parts);
                for (k, m) in &k { let eq = compare(&k[0], a, collation).is_eq(); assert!(if eq { (x..=y).contains(m) } else { !sure || !(x..=y).contains(m) }, "{a:?} {k:?} {parts:?}") }
            }
        } }
    }
    #[test]
    fn numbers_compare_exactly() {
        use Ordering::*;
        let c = |a, b| compare(&a, &b, Collation::Binary);
        assert_eq!(c(Int(9007199254740993), Real(9007199254740992.0)), Greater);
        assert_eq!(c(Int(i64::MAX), Real(9223372036854775807.0)), Less);
        assert_eq!(c(Int(i64::MIN), Real(-9223372036854775808.0)), Equal);
        assert_eq!(c(Int(-1), Real(-1.5)), Greater);
        assert_eq!(c(Int(1), Real(1.5)), Less);
        assert_eq!(c(Real(1.0), Int(1)), Equal);
        assert_eq!(c(Int(3), Text(b"".as_slice().into())), Less);
        assert_eq!(compare(&Text("aB".as_bytes().into()), &Text("Ab ".as_bytes().into()), Collation::NoCase), Less);
        assert_eq!(compare(&Text("a".as_bytes().into()), &Text("a  ".as_bytes().into()), Collation::Rtrim), Equal);
    }
}
