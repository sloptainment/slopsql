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
pub fn put_varint(v: u64, out: &mut Vec<u8>) {
    if v >> 56 != 0 {
        for i in 0..8 { out.push((v >> (57 - 7 * i) & 127) as u8 | 128) }
        out.push(v as u8);
        return;
    }
    let n = (64 - v.leading_zeros()).div_ceil(7).max(1);
    for i in (0..n).rev() { out.push((v >> (7 * i) & 127) as u8 | if i > 0 { 128 } else { 0 }) }
}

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
/// Reads one value.
#[inline]
pub fn value(t: u64, d: &[u8]) -> Cell {
    match t {
        0 | 10 | 11 => Null,
        1..=6 => Int(d.iter().skip(1).fold(d[0] as i8 as i64, |v, c| v << 8 | *c as i64)),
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
/// Compares the first columns of a record with a key.
pub fn compare_start(b: &[u8], key: &[Cell], parts: &[Part]) -> Res<Ordering> {
    let (mut o, mut n) = (Ordering::Equal, 0);
    if key.is_empty() { return Ok(o) }
    columns(b, |i, t, d| {
        let p = parts.get(i).copied().unwrap_or_default();
        o = match (t, &key[i]) {
            (1..=6 | 8 | 9, Int(y)) => { let Int(x) = value(t, d) else { unreachable!() }; x.cmp(y) }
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

/// Writes a record. `old` is for schema formats below 4, which have no 0 and 1 without a body.
pub fn encode(v: &[Cell], old: bool) -> Vec<u8> {
    let (mut head, mut body) = (vec![], vec![]);
    for c in v {
        let t = match c {
            Null => 0,
            Int(i @ 0..=1) if !old => 8 + *i as u64,
            Int(i) => {
                let (t, n) = [(1, 1), (2, 2), (3, 3), (4, 4), (5, 6)].into_iter().find(|(_, n)| { let s = 64 - 8 * n; i << s >> s == *i }).unwrap_or((6, 8));
                body.extend(&i.to_be_bytes()[8 - n as usize..]);
                t
            }
            Real(f) => { body.extend(f.to_be_bytes()); 7 }
            Text(s) => { body.extend_from_slice(s); 13 + 2 * s.len() as u64 }
            Blob(b) => { body.extend_from_slice(b); 12 + 2 * b.len() as u64 }
        };
        put_varint(t, &mut head);
    }
    // the header's length counts itself
    let mut out = vec![];
    let n = (1..10).find(|n| { let mut w = vec![]; put_varint((head.len() + n) as u64, &mut w); w.len() == *n }).expect("some length fits");
    put_varint((head.len() + n) as u64, &mut out);
    out.extend(head);
    out.extend(body);
    out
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
                let mut b = vec![];
                put_varint(v, &mut b);
                assert_eq!(varint(&b).unwrap(), (v, b.len()), "{v}");
                let c = vec![Int(v as i64), Null, Text(vec![b'x'; s].into()), Blob(vec![7; 2 * s].into()), Real(v as f64), Int(-(v as i64 >> 1))];
                for old in [false, true] { assert_eq!(decode(&encode(&c, old)).unwrap(), c) }
            }
        }
        let wide = vec![Int(5); 300];
        assert_eq!(decode(&encode(&wide, false)).unwrap(), wide);
        assert!(varint(&[255; 4]).is_err() && decode(&[9, 1]).is_err() && decode(&[2, 13 + 20]).is_err() && decode(&[]).is_err());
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
