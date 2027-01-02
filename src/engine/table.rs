//! Tables and their indexes: everything that changes stored rows.
//!
//! Each operation either happens whole or, if a unique key would clash, not at all, and returns
//! what is needed to take it back. A row is changed in place when only its table and indexes hold
//! it, which is the usual case; a snapshot or a result that shares it keeps the old one.
use super::ast::Action;
use super::bind::B;
use super::exec::{Fast, Row};
use super::tree::{Entry, Item, Tree};
use super::value::*;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::hash::BuildHasherDefault;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct TableCol { pub name: String, pub ty: Type, pub default: Option<B>, pub not_null: bool, /** GENERATED ALWAYS? */ pub identity: Option<bool>, pub generated: Option<B>, pub next: i64 }
#[derive(Clone, Debug)]
pub struct Foreign { pub name: String, pub cols: Vec<usize>, pub table: String, pub refs: Vec<usize>, pub delete: Action, pub update: Action }
#[derive(Clone, Debug, Default)]
pub struct Table { pub cols: Vec<TableCol>, /** by row id */ pub rows: Tree, pub uniques: Vec<Index>, pub checks: Vec<(String, B)>, pub foreign: Vec<Foreign>, /** the ones that are not unique */ pub indexes: Vec<Index> }

/// A row, its id, and its hint in the index: see `Hint`.
pub type Keyed = (Row, u64, u64);
impl Item for Keyed { fn hint(&self) -> u64 { self.2 } }
/// A unique constraint or an index. `tree` holds every row, NULL keys last; an index on an
/// expression has no columns and an empty tree, and exists only as a name.
#[derive(Clone, Debug)]
pub struct Index { pub name: String, pub cols: Vec<usize>, pub primary: bool, /** made by CREATE INDEX */ pub index: bool, pub tree: Tree<Keyed>, hint: Hint }

/// How an index turns a key into a number that orders as the key does, or is equal. Most
/// comparisons in an index end there, without a look at the row.
#[derive(Clone, Copy, Debug)]
enum Hint {
    /// the `head` of the first column; equal heads mean equal values if `exact`
    One { exact: bool },
    /// the first column in the upper half, where it fits whole, and the second in the lower half,
    /// whole if `both`
    Two { both: bool },
    /// the only column in the upper half and the row's id in the lower half
    Id,
}
impl Hint {
    fn of(t: &[TableCol], cols: &[usize]) -> Hint {
        let small = |i: usize| matches!(t[cols[i]].ty, Type::SmallInt | Type::Int | Type::Date);
        if small(0) { if cols.len() > 1 { Hint::Two { both: small(1) } } else { Hint::Id } } else { Hint::One { exact: t[cols[0]].ty == Type::Time } }
    }
    fn second(both: bool, v: &Value) -> u64 { if both { half(v) } else { head(v) >> 32 } }
    /// For a stored row.
    fn row(self, r: &[Value], id: u64, cols: &[usize]) -> u64 {
        match self {
            Hint::Id => pair(half(&r[cols[0]]), id.min(HALF)),
            Hint::One { .. } => head(&r[cols[0]]),
            Hint::Two { both } => pair(half(&r[cols[0]]), Hint::second(both, &r[cols[1]])),
        }
    }
    /// For a key of `n` leading columns: the hints its rows can have, and how many of the columns
    /// are sure to be equal in all rows with those hints.
    fn key<'v>(self, n: usize, key: impl Fn(usize) -> &'v Value) -> ((u64, u64), usize) {
        let whole = |v: &Value| matches!(v, Value::Int(_) | Value::Date(_) | Value::Time(_));
        let sure = |h: u64, v: &Value| h != 0 && h != HALF && whole(v);
        match self {
            Hint::One { exact } => { let h = head(key(0)); ((h, h), (exact && whole(key(0))) as usize) }
            Hint::Id => { let a = half(key(0)); ((a << 32, a << 32 | HALF), sure(a, key(0)) as usize) }
            Hint::Two { both } => {
                let a = half(key(0));
                let one = sure(a, key(0));
                // the second column orders only rows that are equal in the first
                if n < 2 || !one { return ((a << 32, a << 32 | HALF), one as usize) }
                let b = Hint::second(both, key(1));
                ((a << 32 | b, a << 32 | b), 1 + (both && sure(b, key(1))) as usize)
            }
        }
    }
    /// The hint without the id.
    fn key_part(self, h: u64) -> u64 { if let Hint::Id = self { h >> 32 } else { h } }
    /// How many columns are equal in two stored rows with this hint.
    fn sure(self, h: u64) -> usize {
        match self { Hint::One { exact } => (exact && h != u64::MAX) as usize, Hint::Id => (h >> 32 != HALF) as usize, Hint::Two { both } => if h >> 32 == HALF { 0 } else { 1 + (both && h & HALF != HALF) as usize } }
    }
}
/// The largest integer and NULL share an upper half, and NULL comes last whatever is below.
fn pair(a: u64, b: u64) -> u64 { if a == HALF { u64::MAX } else { a << 32 | b } }
const HALF: u64 = u32::MAX as u64;
const TOP: u64 = 1 << 63;
/// A number that orders as the value does, or is equal; NULL is the largest.
pub fn head(v: &Value) -> u64 {
    let whole = |i: i64| (i as u64 ^ TOP).min(u64::MAX - 1);
    match v {
        Value::Null => u64::MAX,
        Value::Bool(b) => *b as u64,
        Value::Int(i) | Value::Time(i) | Value::Ts(i) => whole(*i),
        Value::Date(d) => whole(*d as i64),
        Value::Dbl(f) => if f.is_nan() { u64::MAX - 1 } else if *f == 0.0 { TOP } else if *f < 0.0 { !f.to_bits() } else { f.to_bits() | TOP },
        // the whole part, which also fits beside integers
        Value::Num(m, 0) => whole(*m),
        Value::Num(m, s) => whole(10i64.checked_pow(*s as u32).map_or(if *m < 0 { -1 } else { 0 }, |p| m.div_euclid(p))),
        Value::Big(d) => { let f = if d.s > 38 { if d.m < 0 { -1 } else { 0 } } else { d.floor().m }; whole(f.clamp(i64::MIN as i128, i64::MAX as i128) as i64) }
        Value::Short(_) | Value::Long(_) => { let b = v.text().as_bytes(); let mut w = [0; 8]; let n = b.len().min(8); w[..n].copy_from_slice(&b[..n]); u64::from_be_bytes(w) }
        Value::Iv(i) => whole((i.span() / DAY as i128) as i64 - (i.span() < 0) as i64),
    }
}
/// The same in 32 bits for a column of 32-bit whole numbers or dates; what it is compared with
/// may be any number, and goes to the nearest end if it is out of range.
fn half(v: &Value) -> u64 { let h = head(v); if h == u64::MAX { return HALF } (((h ^ TOP) as i64).clamp(i32::MIN as i64, i32::MAX as i64) as i32 as u32 ^ 1 << 31) as u64 }

pub fn by_id(a: &Entry, b: &Entry) -> Ordering { a.1.cmp(&b.1) }
/// Order of two values in an index: NULLs last, and equal to each other.
pub fn in_index(a: &Value, b: &Value) -> Ordering { match (a.is_null(), b.is_null()) { (false, false) => a.cmp(b), (x, y) => x.cmp(&y) } }
/// `None` when any column is NULL: such rows never collide and never need a parent.
pub fn key_of(r: &[Value], cols: &[usize]) -> Option<Key> {
    if cols.iter().any(|c| r[*c].is_null()) { return None }
    Some(Key(cols.iter().map(|c| r[*c].clone()).collect()))
}
pub fn duplicate<T>(name: &str) -> Res<T> { err("23505", format!("duplicate key violates unique constraint {name}")) }

fn order(cols: &[usize], hint: Hint) -> impl Fn(&Keyed, &Keyed) -> Ordering + '_ {
    move |a, b| a.2.cmp(&b.2).then_with(|| cols[hint.sure(a.2)..].iter().map(|c| in_index(&a.0[*c], &b.0[*c])).find(|o| o.is_ne()).unwrap_or_else(|| a.1.cmp(&b.1)))
}

impl Index {
    pub fn new(name: String, cols: Vec<usize>, primary: bool, index: bool) -> Index { Index { name, cols, primary, index, tree: Tree::default(), hint: Hint::One { exact: false } } }
    fn entry(&self, r: &Row, id: u64) -> Keyed { (r.clone(), id, self.hint.row(r, id, &self.cols)) }
    /// Same key, and no NULL in it?
    fn twins(&self, a: &Keyed, b: &Keyed) -> bool { self.hint.key_part(a.2) == self.hint.key_part(b.2) && self.cols.iter().all(|c| !a.0[*c].is_null() && a.0[*c].cmp(&b.0[*c]).is_eq() && !b.0[*c].is_null()) }
    /// Sorts entries that are in order of id.
    fn sort(&self, mut v: Vec<Keyed>) -> Vec<Keyed> {
        let order = order(&self.cols, self.hint);
        if v.windows(2).all(|w| order(&w[0], &w[1]).is_lt()) { return v }
        if v.len() < 64 || v.len() > u32::MAX as usize { v.sort_unstable_by(order); return v }
        // by hint with a radix sort, which keeps the order of ids, then the ties by the rest
        let differ = v.iter().fold(0, |d, x| d | (x.2 ^ v[0].2)) & if let Hint::Id = self.hint { !HALF } else { !0 };
        let mut a: Vec<(u64, u32)> = v.iter().enumerate().map(|(i, x)| (x.2, i as u32)).collect();
        let mut b = vec![(0, 0); a.len()];
        let mut shift = 0;
        while shift < 64 {
            // bits that are the same everywhere need no pass
            if differ >> shift == 0 { break }
            shift += (differ >> shift).trailing_zeros();
            let mut n = [0usize; 2048];
            for x in &a { n[(x.0 >> shift) as usize & 2047] += 1 }
            let mut sum = 0;
            for c in &mut n { let k = *c; *c = sum; sum += k }
            for x in &a { let c = &mut n[(x.0 >> shift) as usize & 2047]; b[*c] = *x; *c += 1 }
            std::mem::swap(&mut a, &mut b);
            shift += 11;
        }
        let mut from: Vec<Option<Keyed>> = v.into_iter().map(Some).collect();
        let mut out: Vec<Keyed> = a.iter().map(|x| from[x.1 as usize].take().expect("each index once")).collect();
        let mut i = 0;
        while i < out.len() {
            let h = out[i].2;
            let j = i + out[i..].iter().take_while(|x| x.2 == h).count();
            if j - i > 1 && self.hint.sure(h) < self.cols.len() { out[i..j].sort_unstable_by(&order) }
            i = j;
        }
        out
    }
    /// Builds the tree anew. `unique` refuses clashing keys.
    pub fn build(&mut self, t: &[TableCol], rows: &Tree, unique: bool) -> Res<()> {
        self.tree = Tree::default();
        if self.cols.is_empty() { return Ok(()) }
        self.hint = Hint::of(t, &self.cols);
        let v = self.sort(rows.iter().map(|(r, id)| self.entry(r, *id)).collect());
        if unique && v.windows(2).any(|w| self.twins(&w[0], &w[1])) { return duplicate(&self.name) }
        self.tree = Tree::from_sorted(v);
        Ok(())
    }
    fn add(&mut self, r: &Row, id: u64) { if !self.cols.is_empty() { let x = self.entry(r, id); self.tree.insert(x, order(&self.cols, self.hint)) } }
    fn remove(&mut self, r: &Row, id: u64) { if !self.cols.is_empty() { let x = self.entry(r, id); self.tree.remove(&x, order(&self.cols, self.hint)); } }
    /// Another row with this row's key, unless the key has a NULL.
    pub fn clash(&self, r: &[Value]) -> Option<&Keyed> {
        if self.cols.iter().any(|c| r[*c].is_null()) { return None }
        self.first(|i| &r[self.cols[i]])
    }
    /// The first entry whose columns are `key(0)`, `key(1)` and so on, none of them null.
    pub fn first<'v>(&self, key: impl Fn(usize) -> &'v Value) -> Option<&Keyed> {
        let (h, sure) = self.hint.key(self.cols.len(), &key);
        let at = |x: &Keyed| self.cols.iter().enumerate().skip(sure).map(|(i, c)| in_index(&x.0[*c], key(i))).find(|o| o.is_ne()).unwrap_or(Ordering::Equal);
        self.tree.after(h, |x| at(x).is_lt()).filter(|x| h.0 <= x.2 && x.2 <= h.1 && at(x).is_eq())
    }
    /// The entries whose leading columns are `k`, none of them null, in order.
    pub fn with<'a>(&'a self, k: &'a [Value]) -> impl Iterator<Item = &'a Keyed> + 'a {
        let (h, sure) = self.hint.key(k.len(), |i| &k[i]);
        let at = move |x: &Keyed| k.iter().zip(&self.cols).skip(sure).map(|(v, c)| in_index(&x.0[*c], v)).find(|o| o.is_ne()).unwrap_or(Ordering::Equal);
        self.tree.from(h, move |x| at(x).is_lt()).take_while(move |x| x.2 <= h.1 && at(x).is_eq())
    }
    /// If the index has exactly these columns in some order: where each of its columns is among them.
    pub fn order(&self, cols: &[usize]) -> Option<Vec<usize>> {
        if cols.is_empty() || self.cols.len() != cols.len() { return None }
        self.cols.iter().map(|c| cols.iter().position(|d| d == c)).collect()
    }
    /// How many entries come before the key `k` followed by `v`, or not after it if `equal`.
    fn below(&self, k: &[Value], v: Option<&Value>, equal: bool) -> usize {
        let n = k.len() + v.is_some() as usize;
        let key = |i: usize| k.get(i).unwrap_or_else(|| v.unwrap());
        let (h, sure) = self.hint.key(n, key);
        self.tree.rank(h, |x| { let o = (sure..n).map(|i| in_index(&x.0[self.cols[i]], key(i))).find(|o| o.is_ne()).unwrap_or(Ordering::Equal); o.is_lt() || (equal && o.is_eq()) })
    }
    /// How many entries have a value, not NULL, in the first column. They come first.
    pub fn known(&self) -> usize { self.below(&[], Some(&Value::Null), false) }
    /// Positions of the entries that start with `k` and whose next column is between the bounds.
    pub fn span(&self, k: &[Value], lo: &Option<(Value, bool)>, hi: &Option<(Value, bool)>) -> (usize, usize) {
        let a = match lo { Some((v, ok)) => self.below(k, Some(v), !ok), None if k.is_empty() => 0, None => self.below(k, None, false) };
        let b = match hi {
            Some((v, ok)) => self.below(k, Some(v), *ok),
            // a bound leaves out NULL, which comes last
            None if lo.is_some() => self.below(k, Some(&Value::Null), false),
            None if k.is_empty() => self.tree.len(),
            None => self.below(k, None, true),
        };
        (a, b.max(a))
    }
}

/// Which row ids are in a set, for filtering a whole index.
enum Ids { Bits(Vec<u64>), Hash(HashSet<u64, BuildHasherDefault<Fast>>) }
impl Ids {
    fn of(ids: impl Iterator<Item = u64> + Clone, n: usize) -> Ids {
        let top = ids.clone().max().unwrap_or(0) as usize;
        if top > n * 64 { return Ids::Hash(ids.collect()) }
        let mut b = vec![0u64; top / 64 + 1];
        for i in ids { b[i as usize / 64] |= 1 << (i % 64) }
        Ids::Bits(b)
    }
    fn has(&self, i: u64) -> bool { match self { Ids::Bits(b) => b.get(i as usize / 64).is_some_and(|w| w >> (i % 64) & 1 == 1), Ids::Hash(h) => h.contains(&i) } }
}

/// Writes into a row that several pointers share.
///
/// SAFETY: every pointer to the row must be in the table and its indexes, and no reference into it
/// may be alive. Callers hold the table mutably and have counted the pointers.
unsafe fn poke(r: &Row, c: usize, v: Value) -> Value { unsafe { std::mem::replace(&mut *(Rc::as_ptr(r) as *mut Value).add(c), v) } }

impl Table {
    pub fn col(&self, n: &str) -> Res<usize> { self.cols.iter().position(|c| c.name == n).map_or_else(|| err("42703", format!("column {n} does not exist")), Ok) }
    pub fn cols(&self, v: &[String]) -> Res<Vec<usize>> { v.iter().map(|n| self.col(n)).collect() }
    fn trees(&mut self) -> impl Iterator<Item = &mut Index> { self.uniques.iter_mut().chain(&mut self.indexes).filter(|i| !i.cols.is_empty()) }
    /// Builds every index anew from the rows.
    pub fn rebuild(&mut self) -> Res<()> {
        for u in &mut self.uniques { u.build(&self.cols, &self.rows, true)? }
        for u in &mut self.indexes { u.build(&self.cols, &self.rows, false)? }
        Ok(())
    }
    /// Computes every row anew, keeping the ids.
    pub fn map_rows(&mut self, mut f: impl FnMut(&Row) -> Res<Row>) -> Res<()> {
        self.rows = Tree::from_sorted(self.rows.iter().map(|(r, id)| Ok((f(r)?, *id))).collect::<Res<_>>()?);
        self.rebuild()
    }
    pub fn fill(&mut self, rows: impl Iterator<Item = Row>) -> Res<()> { self.rows = Tree::from_sorted(rows.zip(0..).collect()); self.rebuild() }
    pub fn get(&self, id: u64) -> Option<&Row> { self.rows.after((id, id), |x| x.1 < id).filter(|x| x.1 == id).map(|x| &x.0) }
    /// The next row's id depends only on the rows, so replaying a log gives the same ids.
    pub fn next_id(&self) -> u64 { self.rows.last().map_or(0, |x| x.1 + 1) }
    pub fn nexts(&self) -> Vec<i64> { self.cols.iter().map(|c| c.next).collect() }
    /// The rows where these columns have these non-null values.
    pub fn matching(&self, cols: &[usize], k: &Key) -> Vec<Entry> {
        match self.uniques.iter().chain(&self.indexes).find_map(|u| Some((u, u.order(cols)?))) {
            Some((u, order)) => { let k: Vec<Value> = order.iter().map(|i| k.0[*i].clone()).collect(); let (a, b) = u.span(&k, &None, &None); u.tree.range(a, b).map(|x| (x.0.clone(), x.1)).collect() }
            None => self.rows.iter().filter(|(r, _)| key_of(r, cols).as_ref() == Some(k)).cloned().collect(),
        }
    }

    /// Starts bringing in the parts of the indexes where this row belongs.
    pub fn hurry(&self, r: &[Value], id: u64) { self.rows.hurry(id); for u in self.uniques.iter().chain(&self.indexes) { if !u.cols.is_empty() { u.tree.hurry(u.hint.row(r, id, &u.cols)) } } }
    /// Adds a row; its keys must be known to be free.
    pub fn push(&mut self, r: Row) {
        let id = self.next_id();
        for u in self.trees() { u.add(&r, id) }
        self.rows.insert((r, id), by_id);
    }
    /// Adds many rows at once, or none if any key would clash.
    pub fn push_all(&mut self, rows: Vec<Row>) -> Result<(), Vec<Row>> {
        let first = self.next_id();
        let old = self.rows.len();
        let mut trees = vec![];
        for (i, ix) in self.uniques.iter().chain(&self.indexes).enumerate() {
            if ix.cols.is_empty() { trees.push(None); continue }
            let unique = i < self.uniques.len();
            let order = order(&ix.cols, ix.hint);
            let mut ix = ix.clone();
            if old == 0 { ix.hint = Hint::of(&self.cols, &ix.cols) }
            let mut v = ix.sort(rows.iter().zip(first..).map(|(r, id)| ix.entry(r, id)).collect());
            if unique && v.windows(2).any(|w| ix.twins(&w[0], &w[1])) { return Err(rows) }
            // adding a few to many goes one by one, in order; otherwise merge the two and build afresh
            if v.len() < old / 8 {
                if unique && v.iter().any(|x| ix.clash(&x.0).is_some()) { return Err(rows) }
                for x in v { ix.tree.insert(x, &order) }
            } else {
                if old > 0 {
                    let (mut a, mut b) = (ix.tree.iter().peekable(), v.into_iter().peekable());
                    v = Vec::with_capacity(old + rows.len());
                    loop {
                        match (a.peek(), b.peek()) {
                            (Some(x), Some(y)) => if order(x, y).is_lt() { v.push(a.next().unwrap().clone()) } else { v.extend(b.next()) },
                            (Some(_), None) => v.extend(a.by_ref().cloned()),
                            (None, Some(_)) => v.extend(b.by_ref()),
                            (None, None) => break,
                        }
                    }
                    if unique && v.windows(2).any(|w| ix.twins(&w[0], &w[1])) { return Err(rows) }
                }
                ix.tree = Tree::from_sorted(v);
            }
            trees.push(Some((ix.tree, ix.hint)));
        }
        for (ix, t) in self.uniques.iter_mut().chain(&mut self.indexes).zip(trees) { if let Some((t, h)) = t { ix.tree = t; ix.hint = h } }
        if old == 0 { self.rows = Tree::from_sorted(rows.into_iter().zip(first..).collect()) } else { for x in rows.into_iter().zip(first..) { self.rows.insert(x, by_id) } }
        Ok(())
    }
    /// Takes back the addition of rows from `first` on.
    pub fn pop(&mut self, first: u64) {
        while let Some(x) = self.rows.last().filter(|x| x.1 >= first).cloned() {
            for u in self.trees() { u.remove(&x.0, x.1) }
            self.rows.remove(&x, by_id);
        }
    }

    /// Is this many rows better handled by going through the whole table?
    fn many(&self, n: usize) -> bool { n >= 32 && n > self.rows.len() / 8 }

    /// Removes rows, given by id in any order, and returns them in order.
    pub fn remove(&mut self, ids: &[u64]) -> Vec<Entry> {
        if !self.many(ids.len()) {
            return ids.iter().map(|id| {
                let probe = (Rc::from([]), *id);
                let x = self.rows.remove(&probe, by_id).expect("row exists");
                if ids.len() > 1 { self.hurry(&x.0, x.1) }
                for u in self.trees() { u.remove(&x.0, x.1) }
                x
            }).collect();
        }
        let set = Ids::of(ids.iter().copied(), self.rows.len());
        for u in self.trees() { drop(u.tree.extract(|x| set.has(x.1))) }
        self.rows.extract(|x| set.has(x.1))
    }
    /// Puts removed rows back.
    pub fn restore(&mut self, rows: Vec<Entry>) {
        if !self.many(rows.len()) { for (r, id) in rows { for u in self.trees() { u.add(&r, id) } self.rows.insert((r, id), by_id) } return }
        let mut v: Vec<Entry> = self.rows.iter().cloned().chain(rows).collect();
        v.sort_by_key(|x| x.1);
        self.rows = Tree::from_sorted(v);
        self.rebuild().expect("the keys were unique before");
    }

    /// Writes `vals`, one for each of `cols` for each id, and returns the values that were there.
    /// Fails, changing nothing, if that leaves two rows with one unique key.
    pub fn set(&mut self, cols: &[usize], ids: &[u64], vals: Vec<Value>) -> Res<Vec<Value>> {
        let hit: Vec<bool> = self.uniques.iter().chain(&self.indexes).map(|u| u.cols.iter().any(|c| cols.contains(c))).collect();
        let uniques = self.uniques.len();
        if self.many(ids.len()) {
            // the indexes whose keys change are built again
            let drop_hit = |t: &mut Table| for (u, h) in t.uniques.iter_mut().chain(&mut t.indexes).zip(&hit) { if *h { u.tree = Tree::default() } };
            drop_hit(self);
            let (old, moved) = self.write_all(cols, ids, vals, &hit);
            let most = moved.len() > self.rows.len() / 8;
            let build = |t: &mut Table| -> Res<()> {
                for (i, (u, h)) in t.uniques.iter_mut().chain(&mut t.indexes).zip(&hit).enumerate() {
                    if u.cols.is_empty() { continue }
                    if *h || most { u.build(&t.cols, &t.rows, i < uniques)?; continue }
                    for (r, id) in &moved { let e = u.entry(r, *id); u.tree.set(e, order(&u.cols, u.hint)); }
                }
                Ok(())
            };
            if let Err(e) = build(self) {
                drop_hit(self);
                self.write_all(cols, ids, old, &hit);
                self.rebuild().expect("the keys were unique before");
                return Err(e);
            }
            return Ok(old);
        }
        let old = self.write(cols, ids, vals, &hit);
        // all old keys are gone before any new one comes, so rows can swap keys
        for (n, id) in ids.iter().enumerate() {
            let r = self.get(*id).unwrap().clone();
            for (i, h) in hit.iter().enumerate() {
                if !h { continue }
                if i >= uniques { self.indexes[i - uniques].add(&r, *id); continue }
                if self.uniques[i].clash(&r).is_none() { self.uniques[i].add(&r, *id); continue }
                let e = duplicate(&self.uniques[i].name);
                // take back the entries made so far, then the values
                for id in &ids[..=n] { let r = self.get(*id).unwrap().clone(); for (u, h) in self.uniques.iter_mut().chain(&mut self.indexes).zip(&hit) { if *h { u.remove(&r, *id) } } }
                drop(r);
                self.write(cols, ids, old, &hit);
                for id in ids { let r = self.get(*id).unwrap().clone(); for (u, h) in self.uniques.iter_mut().chain(&mut self.indexes).zip(&hit) { if *h { u.add(&r, *id) } } }
                return e;
            }
        }
        Ok(old)
    }
    /// Writes into one row in place, if only the table, its indexes and `r` hold it and no unique or
    /// foreign key has these columns. Returns the values that were there.
    pub fn poke_one(&mut self, r: &Row, id: u64, cols: &[usize], vals: &mut Vec<Value>) -> Option<Vec<Value>> {
        let hit = |c: &[usize]| c.iter().any(|c| cols.contains(c));
        // a foreign key to this table is to a unique one
        if self.uniques.iter().any(|u| hit(&u.cols)) || self.foreign.iter().any(|f| hit(&f.cols)) || !self.rows.alone() { return None }
        let mut holders = 2;
        for u in self.uniques.iter().chain(&self.indexes).filter(|u| !u.cols.is_empty()) { if !u.tree.alone() { return None } holders += 1 }
        if Rc::strong_count(r) != holders || Rc::weak_count(r) != 0 { return None }
        // an entry whose hint says all about its key can be found after the row has changed
        let was: Vec<u64> = self.indexes.iter_mut().filter(|u| hit(&u.cols)).map(|u| { let h = u.hint.row(r, id, &u.cols); if u.hint.sure(h) < u.cols.len() { u.remove(r, id) } h }).collect();
        let mut old = std::mem::take(vals);
        // SAFETY: counted just above, and no tree shares its nodes with another
        for (c, v) in cols.iter().zip(&mut old) { *v = unsafe { poke(r, *c, std::mem::replace(v, Value::Null)) } }
        for (u, h) in self.indexes.iter_mut().filter(|u| hit(&u.cols)).zip(was) {
            if u.hint.sure(h) == u.cols.len() {
                let new = u.hint.row(r, id, &u.cols);
                if new == h || u.tree.nudge(h, |x| x.2.cmp(&h).then(x.1.cmp(&id)), new, |x| x.2 = new) { continue }
                u.tree.remove(&(r.clone(), id, h), order(&u.cols, u.hint));
            }
            u.add(r, id);
        }
        Some(old)
    }
    /// The writing part of `set`, for a few rows. Takes the rows out of the indexes in `hit`.
    fn write(&mut self, cols: &[usize], ids: &[u64], mut vals: Vec<Value>, hit: &[bool]) -> Vec<Value> {
        let holders = 1 + self.trees().count();
        for (id, new) in ids.iter().zip(vals.chunks_mut(cols.len())) {
            let x = self.rows.find_mut(*id, |y| y.1.cmp(id)).expect("row exists");
            let alone = Rc::strong_count(&x.0) == holders && Rc::weak_count(&x.0) == 0;
            for (u, h) in self.uniques.iter_mut().chain(&mut self.indexes).zip(hit) { if *h { u.remove(&x.0, *id) } }
            if alone {
                // SAFETY: counted just above; removing index entries only lowers the count
                for (c, v) in cols.iter().zip(new) { *v = unsafe { poke(&x.0, *c, std::mem::replace(v, Value::Null)) } }
                continue;
            }
            let mut r = x.0.to_vec();
            for (c, v) in cols.iter().zip(new) { std::mem::swap(&mut r[*c], v) }
            x.0 = r.into();
            // the other indexes must point at the new row
            for (u, h) in self.uniques.iter_mut().chain(&mut self.indexes).zip(hit) {
                if !h && !u.cols.is_empty() { let e = u.entry(&x.0, *id); u.tree.set(e, order(&u.cols, u.hint)); }
            }
        }
        vals
    }
    /// The same for many rows, in one pass. The indexes in `hit` are empty. Also returns the
    /// rows that had to be replaced; the other indexes still point at the old ones.
    fn write_all(&mut self, cols: &[usize], ids: &[u64], mut vals: Vec<Value>, hit: &[bool]) -> (Vec<Value>, Vec<Entry>) {
        let holders = 1 + self.uniques.iter().chain(&self.indexes).zip(hit).filter(|(u, h)| !**h && !u.cols.is_empty()).count();
        let mut moved = vec![];
        let n = cols.len();
        // in order of id, as the rows are
        let sorted = ids.windows(2).all(|w| w[0] < w[1]);
        let mut at: Vec<usize> = if sorted { vec![] } else { (0..ids.len()).collect() };
        at.sort_unstable_by_key(|i| ids[*i]);
        let mut k = 0;
        self.rows.walk(|x| {
            if k == ids.len() { return }
            let i = if sorted { k } else { at[k] };
            if ids[i] != x.1 { return }
            k += 1;
            let new = &mut vals[i * n..(i + 1) * n];
            if Rc::strong_count(&x.0) == holders && Rc::weak_count(&x.0) == 0 {
                // SAFETY: counted just above
                for (c, v) in cols.iter().zip(new) { *v = unsafe { poke(&x.0, *c, std::mem::replace(v, Value::Null)) } }
            } else {
                let mut j = 0;
                // most updates touch few columns, in order
                let r: Row = x.0.iter().enumerate().map(|(c, v)| if cols.get(j) == Some(&c) { j += 1; std::mem::replace(&mut new[j - 1], v.clone()) } else { v.clone() }).collect();
                x.0 = r;
                if j < n { let mut r = x.0.to_vec(); for (c, v) in cols.iter().zip(new).skip(j) { std::mem::swap(&mut r[*c], v) } x.0 = r.into() }
                if holders > 1 { moved.push(x.clone()) }
            }
        });
        debug_assert_eq!(k, ids.len());
        (vals, moved)
    }
}
