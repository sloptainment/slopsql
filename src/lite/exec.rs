//! Runs plans.
use super::ast::{Compound, Conflict, Exclude, Op, Un, Unit};
use super::bulk::{Bar, Groups, One};
use super::func::{self, hash_key, Acc, Agg};
use super::plan::*;
use super::schema::{Index, Table};
use super::value::*;
use super::{fail, json, Conn, Err, Fault, Res};
use crate::sqlite::{sort_mark, Part, body, columns, compare, layout, value, whole_number, Cell, Collation, Cursor};
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub type Row = Rc<[Cell]>;
pub type Sink<'s> = &'s mut dyn FnMut(&mut Run, &[Cell]) -> Res<bool>;
type Go<'s> = &'s mut dyn FnMut(&mut Run) -> Res<bool>;
pub type Map<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<crate::earley::Fx>>;

/// Everything one statement needs while it runs.
pub struct Run<'c> { pub c: &'c mut Conn, pub regs: Vec<Cell>, pub binds: Rc<[Cell]>, pub plans: Vec<Rc<CtePlan>>, ctes: Map<usize, Rc<Vec<Row>>>, subs: Map<usize, Rc<Vec<Row>>>, sets: Map<usize, Rc<(HashSet<Vec<u8>>, bool)>>, /** answers of queries that read rows of others, by what they read */ memos: Map<usize, Memo>, hashes: Map<usize, Rc<Hash>>, depth: usize, /** sources that are queries and were read before */ seen: HashSet<usize>, /** the statement writes, so what a query gives once has to be kept from the start */ pub changing: bool, /** the table an UPDATE or DELETE is for */ pub target: (usize, u32), /** what the statement says to do about conflicts */ pub or: Option<Conflict>, /** rows changed so far */ pub counted: i64, partners: HashMap<usize, HashSet<usize>>, /** the query that groups what is being read */ groups: Option<Box<Groups>>, bar: Option<Box<Bar>>, /** buffers */ pub b: Scraps }
/// Buffers that go from one statement to the next, for their memory.
#[derive(Default)]
pub struct Scraps { regs: Vec<Cell>, pub lay: Vec<(u64, u32)>, pub open: Vec<u32>, /** new numbers for a record: where, and their bytes */ pub poke: Vec<(usize, [u8; 8], usize)>, /** buffers */ pub lay2: Vec<(u64, u32)>, pub rec: Vec<u8>, pub out: Vec<u8>, pub spare: (Vec<Cell>, Vec<Cell>), pub keys: Vec<Cell> }
#[derive(Default)]
struct Memo { by: HashMap<Vec<u8>, Rc<Vec<Row>>>, hits: u32, misses: u32, /** it does not pay */ off: bool }
struct Hash { /** the table it is from */ table: Option<(usize, u32)>, rows: Vec<Row>, index: HashMap<Vec<u8>, Vec<u32>> }

pub fn sort_cmp(a: &Cell, b: &Cell, desc: bool, first: bool, c: Collation) -> Ordering {
    match (matches!(a, Null), matches!(b, Null)) { (true, true) => Ordering::Equal, (true, _) => if first { Ordering::Less } else { Ordering::Greater }, (_, true) => if first { Ordering::Greater } else { Ordering::Less }, _ => { let o = compare(a, b, c); if desc { o.reverse() } else { o } } }
}
fn holds(op: Op, o: Ordering) -> bool { match op { Op::Eq | Op::Is => o.is_eq(), Op::Ne | Op::IsNot => o.is_ne(), Op::Lt => o.is_lt(), Op::Le => o.is_le(), Op::Gt => o.is_gt(), _ => o.is_ge() } }
fn logic(b: Option<bool>) -> Cell { b.map_or(Null, int) }
/// The row id a value stands for, if it is one.
pub fn as_rowid(c: &Cell) -> Option<i64> { match soften(c.clone(), Some(Aff::Numeric)) { Int(i) => Some(i),  Real(f) => if f == 0.0 { Some(0) } else { whole(f) }, _ => None } }

/// Does a query without grouping and the like read this table (its database and root)?
fn plain_over(s: &Sel, t: (usize, u32)) -> bool {
    let Body::Core(c) = &s.body else { return false };
    s.limit.is_none() && s.order.is_empty() && !c.distinct && c.group.is_none() && c.wins.is_empty()
        && c.levels.iter().any(|l| match &l.src { Source::Table(x) => (x.db, x.root) == t, Source::Query(q) => plain_over(&q.sel, t), _ => false })
}
impl<'c> Run<'c> {
    pub fn new(c: &'c mut Conn, regs: usize, binds: Rc<[Cell]>, plans: Vec<Rc<CtePlan>>) -> Run<'c> { let mut b = c.scraps.take().unwrap_or_default();
        let mut r = std::mem::take(&mut b.regs);
        r.resize(regs, Null);
        Run { c, regs: r, b, binds, plans, ctes: Map::default(), subs: Map::default(), sets: Map::default(), memos: Map::default(), hashes: Map::default(), depth: 0, seen: HashSet::new(), changing: false, target: (0, 0), or: None, counted: 0, partners: HashMap::new(), groups: None, bar: None }
    }
    /// Leaves the buffers for the next statement.
    pub fn done(mut self) { self.regs.clear(); self.b.regs = self.regs; self.c.scraps = Some(self.b) }

    // ---- expressions ----

    /// A value that is already there.
    #[inline(always)]
    fn peek<'s>(&'s self, x: &'s X) -> Option<&'s Cell> { match x { X::Reg(r) => Some(&self.regs[*r]), X::Lit(c) => Some(c), X::Bind(i) => Some(self.binds.get(*i).unwrap_or(&Null)), _ => None } }
    pub fn holds(&mut self, x: &X) -> Res<bool> {
        if let X::Cmp(op, a, b, aff, c) = x {
            if let (Some(p), Some(q)) = (self.peek(a), self.peek(b)) {
                match (p, q) { (Int(p), Int(q)) if *aff != Some(Aff::Text) => return Ok(holds(*op, p.cmp(q))), (Null, _) | (_, Null) if !matches!(op, Op::Is | Op::IsNot) => return Ok(false), (Text(p), Text(q)) if *c == Collation::Binary && !matches!(aff, Some(Aff::Numeric)) => return Ok(holds(*op, p.cmp(q))), _ => {} }
            }
        }
        if let X::Cmp(op, a, b, aff, _) = x { if *aff != Some(Aff::Text) { if let (Some(p), Some(q)) = (self.whole(a), self.whole(b)) { return Ok(holds(*op, p.cmp(&q))) } } }
        Ok(truth(&self.eval(x)?) == Some(true))
    }
    fn cmp(op: Op, a: Cell, b: Cell, aff: Option<Aff>, c: Collation) -> Option<bool> {
        let null = matches!(a, Null) || matches!(b, Null);
        if null && !matches!(op, Op::Is | Op::IsNot) { return None }
        Some(holds(op, compare(&soften(a, aff), &soften(b, aff), c)))
    }
    /// The value of sums and the like of integers. `None` if it is anything else.
    #[inline]
    pub fn whole(&self, x: &X) -> Option<i64> {
        match x {
            X::Reg(r) => if let Int(i) = self.regs[*r] { Some(i) } else { None },
            X::Lit(Int(i)) => Some(*i),
            X::Bind(i) => if let Some(Int(i)) = self.binds.get(*i) { Some(*i) } else { None },
            X::Bin(op, a, b) => {
                let (a, b) = (self.whole(a)?, self.whole(b)?);
                match op { Op::Add => a.checked_add(b), Op::Sub => a.checked_sub(b), Op::Mul => a.checked_mul(b), Op::Div if b != 0 => a.checked_div(b), Op::Rem if b != 0 => Some(a.wrapping_rem(b)), Op::BitAnd => Some(a & b), Op::BitOr => Some(a | b), _ => None }
            }
            _ => None,
        }
    }
    pub fn eval(&mut self, x: &X) -> Res<Cell> {
        Ok(match x {
            X::Lit(c) => c.clone(),
            X::Reg(r) => self.regs[*r].clone(),
            X::Bind(i) => self.binds.get(*i).cloned().unwrap_or(Null),
            X::Cmp(op, a, b, aff, c) => { let (a, b) = (self.eval(a)?, self.eval(b)?); logic(Self::cmp(*op, a, b, *aff, *c)) }
            X::And(a, b) => { let p = truth(&self.eval(a)?); if p == Some(false) { return Ok(Int(0)) } let q = truth(&self.eval(b)?); if q == Some(false) { Int(0) } else { logic(p.and(q)) } }
            X::Or(a, b) => { let p = truth(&self.eval(a)?); if p == Some(true) { return Ok(Int(1)) } let q = truth(&self.eval(b)?); if q == Some(true) { Int(1) } else { logic(p.and(q)) } }
            X::Un(u, a) => { let v = self.eval(a)?; match u { Un::Plus => v, Un::Not => logic(truth(&v).map(|b| !b)), Un::BitNot => if matches!(v, Null) { Null } else { Int(!to_int(&v)) }, Un::Neg => match to_num(&v) { Int(i) => i.checked_neg().map_or_else(|| Real(-(i as f64)), Int), Real(f) => Real(0.0 - f), c => c } } }
            X::Bin(op, a, b) => { if let Some(i) = self.whole(x) { return Ok(Int(i)) } let (a, b) = (self.eval(a)?, self.eval(b)?); binary(*op, &a, &b) }
            X::Truth(a, want, not) => { let t = truth(&self.eval(a)?); int((t == Some(*want)) != *not) }
            X::Null(not, a) => { let n = match self.peek(a) { Some(v) => matches!(v, Null), None => matches!(self.eval(a)?, Null) }; int(n != *not) }
            X::Cast(a, t) => cast(&self.eval(a)?, t),
            X::In(not, a, v, aff, c) => {
                if v.is_empty() { return Ok(int(*not)) }
                let a = self.eval(a)?;
                if matches!(a, Null) { return Ok(Null) }
                let a = soften(a, *aff);
                let mut null = false;
                for y in v { let y = self.eval(y)?; if matches!(y, Null) { null = true } else if compare(&a, &soften(y, *aff), *c).is_eq() { return Ok(int(!*not)) } }
                if null { Null } else { int(*not) }
            }
            X::InSel(not, a, q, how) => self.in_query(*not, a, q, how)?,
            X::Case(held, v, other) => { if let Some(h) = held { let c = self.eval(&h.0)?; self.regs[h.1] = c } for (c, r) in v { if self.holds(c)? { return self.eval(r) } } match other { Some(e) => self.eval(e)?, None => Null } }
            X::Coalesce(v) => { for x in v { let c = self.eval(x)?; if !matches!(c, Null) { return Ok(c) } } Null }
            X::Fn(n, a, json, c) => {
                let mut v: Vec<Cell> = Vec::with_capacity(a.len());
                for x in a { v.push(self.eval(x)?) }
                match *n {
                    "\0text" => apply(v.swap_remove(0), Aff::Text), "\0numeric" => apply(v.swap_remove(0), Aff::Numeric), "\0integer" => apply(v.swap_remove(0), Aff::Integer), "\0real" => apply(v.swap_remove(0), Aff::Real),
                    n => func::call(n, &v, json, *c, &mut self.c.world).or_else(fail)?,
                }
            }
            X::CmpRow(op, a, b, how) => {
                let eq = matches!(op, Op::Eq | Op::Ne | Op::Is | Op::IsNot);
                let mut null = false;
                for (i, ((x, y), (aff, c))) in a.iter().zip(b).zip(how).enumerate() {
                    let (x, y) = (self.eval(x)?, self.eval(y)?);
                    let last = i + 1 == a.len();
                    if eq { match Self::cmp(if matches!(op, Op::Is | Op::IsNot) { Op::Is } else { Op::Eq }, x, y, *aff, *c) { Some(true) => {} Some(false) => return Ok(int(matches!(op, Op::Ne | Op::IsNot))), None => null = true } continue }
                    if matches!(x, Null) || matches!(y, Null) { return Ok(Null) }
                    let o = compare(&soften(x, *aff), &soften(y, *aff), *c);
                    if o.is_ne() || last { return Ok(int(holds(*op, o))) }
                }
                if null { Null } else { int(matches!(op, Op::Eq | Op::Is)) }
            }
            X::Sub(q, n) => { let r = self.rows(q, Some(1))?; r.first().map_or(Null, |r| r[*n].clone()) }
            X::Exists(q) => int(!self.rows(q, Some(1))?.is_empty()),
            X::Row(_) => return fail("row value misused"),
            X::Raise(k, m) => { let m = match m { Some(m) => string(&self.eval(m)?), None => String::new() }; return Err(Fault { code: if *k == Conflict::Ignore { 1 } else { 1811 }, message: m, how: Some(*k) }.into()) }
        })
    }
    /// The rows of a query, at most `most` if given; kept if they cannot change.
    /// The answer of a query that reads rows of others, unless it was asked the same before.
    fn remembered(&mut self, q: &Sub, with: &[Cell], f: impl FnOnce(&mut Run) -> Res<Rc<Vec<Row>>>) -> Res<Rc<Vec<Row>>> {
        if !q.steady || self.changing || self.memos.get(&q.id).is_some_and(|m| m.off) { return f(self) }
        let mut key = vec![];
        crate::sqlite::encode_into(q.outer.iter().map(|r| &self.regs[*r]).chain(with), false, &mut key);
        if let Some(m) = self.memos.get_mut(&q.id) { if let Some(r) = m.by.get(&key) { m.hits += 1; return Ok(r.clone()) } }
        let r = f(self)?;
        let m = self.memos.entry(q.id).or_default();
        m.misses += 1;
        if m.misses >= 64 && m.hits < m.misses / 4 { *m = Memo { off: true, ..Memo::default() }; return Ok(r) }
        if m.by.len() >= 1000 { m.by.clear() }
        if r.len() <= 1000 { m.by.insert(key, r.clone()); }
        Ok(r)
    }
    fn rows(&mut self, q: &Rc<Sub>, most: Option<usize>) -> Res<Rc<Vec<Row>>> {
        if !q.outer.is_empty() { return self.remembered(q, &[], |run| run.rows_(q, most)) }
        self.rows_(q, most)
    }
    fn rows_(&mut self, q: &Rc<Sub>, most: Option<usize>) -> Res<Rc<Vec<Row>>> {
        let keep = q.steady && q.outer.is_empty();
        if keep { if let Some(r) = self.subs.get(&q.id) { return Ok(r.clone()) } }
        let mut out = vec![];
        self.select(&q.sel, &mut |_, r| { out.push(r.into()); Ok(most.is_none_or(|m| out.len() < m)) })?;
        let r = Rc::new(out);
        if keep { self.subs.insert(q.id, r.clone()); }
        Ok(r)
    }
    fn in_query(&mut self, not: bool, a: &[X], q: &Rc<Sub>, how: &[(Option<Aff>, Collation)]) -> Res<Cell> {
        let mut v = vec![];
        for (x, h) in a.iter().zip(how) { let c = self.eval(x)?; v.push(soften(c, h.0)) }
        let key = |v: &[Cell]| { let mut k = vec![]; for (c, h) in v.iter().zip(how) { hash_key(c, h.1, &mut k) } k };
        if q.steady && q.outer.is_empty() {
            // a set of all rows, and whether any has a NULL
            let set = match self.sets.get(&q.id) { Some(s) => s.clone(), None => {
                let (mut set, mut null) = (HashSet::new(), false);
                self.select(&q.sel, &mut |_, r| { let r: Vec<Cell> = r.iter().zip(how).map(|(c, h)| soften(c.clone(), h.0)).collect(); null |= r.iter().any(|c| matches!(c, Null)); set.insert(key(&r)); Ok(true) })?;
                let s = Rc::new((set, null));
                self.sets.insert(q.id, s.clone());
                s
            } };
            if set.0.is_empty() { return Ok(int(not)) }
            if !v.iter().any(|c| matches!(c, Null)) { if set.0.contains(&key(&v)) { return Ok(int(!not)) } if !set.1 { return Ok(int(not)) } if v.len() == 1 { return Ok(Null) } }
            if v.len() == 1 { return Ok(Null) }
        }
        let r = self.remembered(q, &v, |run| Ok(Rc::new(vec![Row::from([run.in_rows(not, &v, q, how)?])])))?;
        Ok(r[0][0].clone())
    }
    fn in_rows(&mut self, not: bool, v: &[Cell], q: &Rc<Sub>, how: &[(Option<Aff>, Collation)]) -> Res<Cell> {
        let (mut hit, mut null) = (false, false);
        self.select(&q.sel, &mut |_, r| {
            let mut t = Some(true);
            for ((x, y), h) in v.iter().zip(r).zip(how) { match Self::cmp(Op::Eq, x.clone(), y.clone(), h.0, h.1) { Some(false) => { t = Some(false); break } None => t = None, _ => {} } }
            match t { Some(true) => { hit = true; return Ok(false) } None => null = true, _ => {} }
            Ok(true)
        })?;
        Ok(if hit { int(!not) } else if null { Null } else { int(not) })
    }

    // ---- queries ----

    pub fn select(&mut self, s: &Sel, sink: Sink) -> Res<()> {
        self.depth += 1;
        if self.depth > 200 { return fail("too many nested queries") }
        let r = self.select_in(s, sink);
        self.depth -= 1;
        r
    }
    fn number(&mut self, x: &Option<X>) -> Res<Option<i64>> { let Some(x) = x else { return Ok(None) }; let c = self.eval(x)?; match apply(c, Aff::Numeric) { Int(i) => Ok(Some(i)), _ => Err(Fault { code: 20, message: "datatype mismatch".into(), how: None }.into()) } }
    fn select_in(&mut self, s: &Sel, sink: Sink) -> Res<()> {
        let limit = self.number(&s.limit)?.filter(|n| *n >= 0);
        let mut skip = self.number(&s.offset)?.unwrap_or(0).max(0);
        if limit == Some(0) { return Ok(()) }
        let mut left = limit.unwrap_or(i64::MAX);
        let n = s.names.len();
        let mut pass = |run: &mut Run, r: &[Cell]| -> Res<bool> { if skip > 0 { skip -= 1; return Ok(true) } left -= 1; Ok(sink(run, &r[..n])? && left > 0) };
        if s.order.is_empty() { return self.body(s, &mut pass).map(|_| ()) }
        // with a limit, only so many rows can matter
        let most = limit.map(|l| l.saturating_add(self.number(&s.offset).ok().flatten().unwrap_or(0).max(0)) as usize).unwrap_or(usize::MAX);
        let by: Vec<_> = s.order.iter().map(|o| (o.x, o.desc, o.first, o.coll)).collect();
        let (mut rows, mut full) = (Sorter::new(by), false);
        let bar = match &s.body { Body::Core(c) if most < 100_000 && !self.changing => Bar::plan(c, s.order[0].x, s.order[0].desc).map(Box::new), _ => None };
        let outer = std::mem::replace(&mut self.bar, bar);
        self.body(s, &mut |run, r| {
            let m = rows.mark(r);
            if full && rows.late(m, r) { return Ok(true) }
            rows.push(m, r);
            if most < 100_000 && rows.at.len() >= (2 * most).max(256) { rows.keep(most); full = most > 0; if let (Some(b), true) = (&mut run.bar, full) { b.last = if let Int(i) = &rows.row(rows.at[rows.worst()].1)[s.order[0].x] { Some(*i) } else { None } } }
            Ok(true)
        })?;
        self.bar = outer;
        rows.sort();
        for k in 0..rows.at.len() { if !pass(self, rows.row(rows.at[k].1))? { break } }
        Ok(())
    }
    /// Rows before sorting, with the values only for sorting after the others.
    fn body(&mut self, s: &Sel, sink: Sink) -> Res<bool> {
        match &s.body {
            Body::Values(v) => { for r in v { let mut out = Vec::with_capacity(r.len()); for x in r { out.push(self.eval(x)?) } if !sink(self, &out)? { return Ok(false) } } Ok(true) }
            Body::Core(c) => self.core(c, sink),
            Body::Compound(first, rest) => {
                if rest.iter().all(|r| r.0 == Compound::UnionAll) { if !self.core(first, sink)? { return Ok(false) } for (_, c) in rest { if !self.core(c, sink)? { return Ok(false) } } return Ok(true) }
                let colls = &first.colls;
                let key = |r: &[Cell]| { let mut k = vec![]; for (c, l) in r.iter().zip(colls) { hash_key(c, *l, &mut k) } k };
                let mut rows: Vec<Row> = vec![];
                self.core(first, &mut |_, r| { rows.push(r.into()); Ok(true) })?;
                let mut sorted = false;
                for (op, c) in rest {
                    if *op == Compound::UnionAll { self.core(c, &mut |_, r| { rows.push(r.into()); Ok(true) })?; sorted = false; continue }
                    let mut other = HashMap::new();
                    self.core(c, &mut |_, r| { other.entry(key(r)).or_insert_with(|| Row::from(r)); Ok(true) })?;
                    let mut seen = HashSet::new();
                    match op { Compound::Union => { /* of equal rows the one that comes last in the query */ rows.retain(|r| { let k = key(r); !other.contains_key(&k) && seen.insert(k) }); rows.extend(other.into_values()) } Compound::Except => rows.retain(|r| { let k = key(r); !other.contains_key(&k) && seen.insert(k) }), _ => rows.retain(|r| { let k = key(r); other.contains_key(&k) && seen.insert(k) }) }
                    sorted = true;
                }
                // SQLite finds duplicates by sorting, and programs have come to rely on the order
                if sorted { rows.sort_by(|a, b| a.iter().zip(b.iter()).zip(colls).map(|((x, y), c)| compare(x, y, *c)).find(|o| o.is_ne()).unwrap_or(Ordering::Equal)) }
                for r in rows { if !sink(self, &r)? { return Ok(false) } }
                Ok(true)
            }
        }
    }
    pub fn plain_core(&mut self, c: &Core_, sink: Sink) -> Res<bool> { self.core(c, sink) }
    fn core(&mut self, c: &Core_, sink: Sink) -> Res<bool> {
        if let Some(v) = &c.values { for r in v { let mut out = Vec::with_capacity(r.len()); for x in r { out.push(self.eval(x)?) } if !sink(self, &out)? { return Ok(false) } } return Ok(true) }
        let mut seen = HashSet::new();
        let n = c.out.len();
        let mut buf: Vec<Cell> = Vec::with_capacity(n + c.extra.len());
        let mut emit = |run: &mut Run| -> Res<bool> {
            buf.clear();
            for x in c.out.iter().chain(&c.extra) { let v = match run.peek(x) { Some(v) => v.clone(), None => run.eval(x)? }; buf.push(v) }
            if c.distinct { let mut k = vec![]; for (v, l) in buf[..n].iter().zip(&c.colls) { hash_key(v, *l, &mut k) } if !seen.insert(k) { return Ok(true) } }
            sink(run, &buf)
        };
        let mut none = false;
        for x in &c.pre { if !self.holds(x)? { if c.group.as_ref().is_some_and(|g| g.keys.is_empty()) { none = true; break } return Ok(true) } }
        if c.wins.is_empty() { return match &c.group { Some(g) => self.groups(c, g, none, &mut emit), None => self.level(c, 0, &mut emit) } }
        // windows look at all rows at once
        let keep: Vec<usize> = c.keep.iter().copied().chain(c.group.iter().flat_map(|g| g.aggs.iter().map(|a| a.reg))).collect();
        let (mut rows, mut n): (Vec<Cell>, usize) = (vec![], 0);
        let mut save = |run: &mut Run| -> Res<bool> { n += 1; for r in &keep { rows.push(run.regs[*r].clone()) } Ok(true) };
        match &c.group { Some(g) => self.groups(c, g, none, &mut save)?, None => self.level(c, 0, &mut save)? };
        let mut vals: Vec<Vec<Cell>> = vec![];
        let mut order: Vec<u32> = (0..n as u32).collect();
        for (k, w) in c.wins.iter().enumerate() { let (v, o) = self.window(w, &keep, &rows, n)?; vals.push(v); if k == 0 { order = o } }
        for i in order {
            let i = i as usize;
            for (r, v) in keep.iter().zip(&rows[i * keep.len()..]) { self.regs[*r] = v.clone() }
            for (w, v) in c.wins.iter().zip(&mut vals) { self.regs[w.reg] = std::mem::replace(&mut v[i], Null) }
            if !emit(self)? { return Ok(false) }
        }
        Ok(true)
    }

    // ---- grouping ----

    fn groups(&mut self, c: &Core_, g: &Group, none: bool, go: Go) -> Res<bool> {
        // how many rows a table has needs no look at them
        if let ([l], true, [a], false) = (&c.levels[..], g.keys.is_empty() && c.pre.is_empty() && c.keep.is_empty(), &g.aggs[..], none) {
            if let (Source::Table(t), true) = (&l.src, a.kind == Agg::Count && a.args.is_empty() && a.filter.is_none() && l.tests.is_empty() && l.quick.is_empty() && l.on.is_empty()) { if matches!(l.access, Access::Scan(_) | Access::RowidRange(None, None, _)) || matches!(&l.access, Access::Index { ix, eq, lo: None, hi: None, .. } if eq.is_empty() && ix.filter.is_none()) { let n = self.c.dbs[t.db].file.count(t.root)?; self.regs[a.reg] = Int(n as i64); if let Some(h) = &c.having { if !self.holds(h)? { return Ok(true) } } return go(self) } }
        }
        let fresh = |key: Vec<Cell>| Groups::fresh(g, c, key);
        let mut all = Box::new(Groups::default());
        if !self.changing { all.plan(c, g) }
        if g.keys.is_empty() { all.all.push(fresh(vec![])) }
        // columns beside a MIN or MAX come from the row that has it, the last of them if there are
        // more, and otherwise from the first row
        let best = g.aggs.iter().rposition(|a| matches!(a.kind, Agg::Min | Agg::Max));
        let mut args: Vec<Cell> = vec![];
        let mut first = g.keys.is_empty();
        let outer = self.groups.replace(all);
        if !none {
            self.level(c, 0, &mut |run| {
                let mut all_ = run.groups.take().expect("put there");
                let Groups { all, index, ints, .. } = &mut *all_;
                let mut new = std::mem::take(&mut first);
                let i = if g.keys.is_empty() { 0 } else {
                    let lone = if let [k] = &g.keys[..] { match run.peek(k) { Some(Int(i)) => Some(*i), _ => None } } else { None };
                    let n = all.len();
                    let i = if let Some(k) = lone { *ints.entry(k as u64).or_insert(n) } else {
                        let (mut key, mut b) = (Vec::with_capacity(g.keys.len()), vec![]);
                        for (x, l) in g.keys.iter().zip(&g.colls) { let v = run.eval(x)?; hash_key(&v, *l, &mut b); key.push(v) }
                        let i = if let [Int(k)] = key[..] { *ints.entry(k as u64).or_insert(n) } else if let [Real(f)] = key[..] { match equal_int(f) { Some(k) => *ints.entry(k as u64).or_insert(n), None => *index.entry(b).or_insert(n) } } else { *index.entry(b).or_insert(n) };
                        if i == n { all.push(fresh(key)); new = true }
                        i
                    };
                    if i == n && all.len() == n { let Some(k) = lone else { unreachable!() }; all.push(fresh(vec![Int(k)])); new = true }
                    i
                };
                let o = &mut all[i];
                let mut take = new;
                for (k, a) in g.aggs.iter().enumerate() {
                    if let Some(f) = &a.filter { if !run.holds(f)? { continue } }
                    if a.order.is_empty() {
                        let b = match &a.args[..] { [] => { o.accs[k].tick(); continue } [x] => match run.peek(x) { Some(v) => Some(o.accs[k].one(v, a.coll).or_else(fail)?), None => None }, _ => None };
                        if let Some(b) = b { if best == Some(k) { take = b || new } continue }
                    }
                    args.clear();
                    for x in &a.args { let v = match run.peek(x) { Some(v) => v.clone(), None => run.eval(x)? }; args.push(v) }
                    if !a.order.is_empty() { let mut key = vec![]; for (x, ..) in &a.order { key.push(run.eval(x)?) } o.late[k].push((key, args.clone())); continue }
                    let b = o.accs[k].add(&args, &a.json, a.coll).or_else(fail)?;
                    if best == Some(k) { take = b || new }
                }
                if take { for (s, r) in o.saved.iter_mut().zip(&c.keep) { *s = run.regs[*r].clone() } }
                let go = !(g.first && o.accs[0].any());
                run.groups = Some(all_);
                Ok(go)
            })?;
        }
        let mut all = std::mem::replace(&mut self.groups, outer).expect("put there").all;
        // SQLite groups by sorting, so groups come in the order of their keys
        if !g.keys.is_empty() { all.sort_by(|a, b| a.key.iter().zip(&b.key).zip(&g.colls).map(|((x, y), c)| compare(x, y, *c)).find(|o| o.is_ne()).unwrap_or(Ordering::Equal)) }
        for mut o in all {
            for (k, a) in g.aggs.iter().enumerate() {
                if !a.order.is_empty() {
                    o.late[k].sort_by(|x, y| x.0.iter().zip(&y.0).zip(&a.order).map(|((p, q), t)| sort_cmp(p, q, t.1, t.2, t.3)).find(|o| o.is_ne()).unwrap_or(Ordering::Equal));
                    for (_, v) in std::mem::take(&mut o.late[k]) { o.accs[k].add(&v, &a.json, a.coll).or_else(fail)?; }
                }
                self.regs[a.reg] = o.accs[k].finish().or_else(fail)?;
            }
            for (s, r) in o.saved.into_iter().zip(&c.keep) { self.regs[*r] = s }
            if let Some(h) = &c.having { if !self.holds(h)? { continue } }
            if !go(self)? { return Ok(false) }
        }
        Ok(true)
    }

    // ---- joins ----

    pub fn level(&mut self, c: &Core_, k: usize, go: Go) -> Res<bool> {
        let Some(l) = c.levels.get(k) else { return go(self) };
        // a run that was stopped early may have left some
        if k == 0 { for l in c.levels.iter().filter(|l| l.right) { self.partners.remove(&l.id); } }
        let mut matched = false;
        let mut hits: HashSet<usize> = HashSet::new();
        let mut at = 0;
        let more = self.read(l, &mut |run| {
            at += 1;
            run.c.tick()?;
            for x in &l.on { if !run.holds(x)? { return Ok(true) } }
            matched = true;
            if l.right { hits.insert(at); }
            for x in &l.tests { if !run.holds(x)? { return Ok(true) } }
            run.level(c, k + 1, go)
        })?;
        if !more { return Ok(false) }
        let blank = |run: &mut Run, l: &Level| for r in l.base..=l.base + l.width { run.regs[r] = Null };
        if l.left && !matched {
            blank(self, l);
            let mut ok = true;
            for x in &l.tests { if !self.holds(x)? { ok = false; break } }
            if ok && !self.level(c, k + 1, go)? { return Ok(false) }
        }
        if l.right {
            // remember, over all rows on the left, which rows on the right found a partner
            let id = l.id;
            let all = self.partners.entry(id).or_default();
            all.extend(hits);
            if k > 0 { return Ok(true) }
        }
        // after the outermost loop: rows on the right that no row on the left went with
        if k == 0 {
            for (j, r) in c.levels.iter().enumerate().filter(|(_, l)| l.right) {
                let seen = self.partners.remove(&r.id).unwrap_or_default();
                for l in &c.levels[..j] { blank(self, l) }
                let mut at = 0;
                let more = self.read(r, &mut |run| {
                    at += 1;
                    if seen.contains(&at) { return Ok(true) }
                    for l in &c.levels[..j] { blank(run, l) }
                    for l in &c.levels[..j] { for x in &l.tests { if !run.holds(x)? { return Ok(true) } } }
                    for x in &r.tests { if !run.holds(x)? { return Ok(true) } }
                    run.level(c, j + 1, go)
                })?;
                if !more { return Ok(false) }
            }
        }
        Ok(true)
    }
    /// A table was written: what was gathered from it is out of date.
    pub fn wrote(&mut self, t: &Table) { if !self.hashes.is_empty() { self.hashes.retain(|_, h| h.table != Some((t.db, t.root))) } }
    fn to_reals(&mut self, l: &Level) { for i in &l.reals { let r = &mut self.regs[l.base + i]; if let Int(i) = r { *r = Real(*i as f64) } } }
    /// Puts each row of a source into its registers in turn, by the way the plan chose.
    pub fn read(&mut self, l: &Level, f: Go) -> Res<bool> {
        if let Access::Hash(keys) = &l.access { return self.read_hash(l, keys, f) }
        match &l.src {
            Source::Table(t) => self.read_table(l, t, f),
            Source::Cte(id) if !self.ctes.contains_key(id) && self.seen.insert(usize::MAX - id) && self.plans.iter().any(|p| p.id == *id && p.chain().is_some()) => {
                let p = self.plans.iter().find(|p| p.id == *id).cloned().expect("just seen");
                let (b, w, mut i) = (l.base, l.width, 0);
                self.follow(&p, &mut |run, r| { i += 1; run.regs[b..b + w].clone_from_slice(r); run.to_reals(l); run.regs[b + w] = Int(i); f(run) })
            }
            _ => {
                // one source that is a query can hand over its rows as they come
                let rows = match self.stored(l)? { Some(r) => r, None => {
                    let Source::Query(q) = &l.src else { unreachable!() };
                    let (b, w) = (l.base, l.width);
                    let mut more = true;
                    self.select(&q.sel, &mut |run, r| { run.regs[b..b + w].clone_from_slice(r); run.to_reals(l); more = f(run)?; Ok(more) })?;
                    return Ok(more);
                } };
                for (i, r) in rows.iter().enumerate() { self.regs[l.base..l.base + l.width].clone_from_slice(r); self.to_reals(l); self.regs[l.base + l.width] = Int(i as i64 + 1); if !f(self)? { return Ok(false) } }
                Ok(true)
            }
        }
    }
    /// The rows of a source that is not a table. `None` if it should be run on the spot.
    fn stored(&mut self, l: &Level) -> Res<Option<Rc<Vec<Row>>>> {
        Ok(Some(match &l.src {
            // over a table that is changing, a plain query is part of the one around it and sees what it is now
            Source::Query(q) if self.target != (0, 0) && q.outer.is_empty() && plain_over(&q.sel, self.target) => return Ok(None),
            Source::Query(q) => { if q.steady && q.outer.is_empty() && !self.subs.contains_key(&q.id) && (!self.seen.insert(q.id) || self.changing) || self.subs.contains_key(&q.id) { self.rows(q, None)? } else if q.steady && !q.outer.is_empty() && !self.changing && !self.seen.insert(q.id) { self.rows(q, None)? } else { return Ok(None) } }
            Source::Cte(id) => self.cte(*id)?,
            Source::Func(n, a) => { let mut v = vec![]; for x in a { v.push(self.eval(x)?) } Rc::new(match *n { "json_each" | "json_tree" => json::rows(&v, *n == "json_tree").or_else(fail)?.into_iter().map(|mut r| { r.push(v.first().cloned().unwrap_or(Null)); r.push(v.get(1).cloned().unwrap_or(Null)); r.into() }).collect(), n => super::pragma::rows(self.c, n, &v)?.into_iter().map(Row::from).collect() }) }
            Source::Table(_) => unreachable!(),
        }))
    }
    /// A recursive query whose steps only look at the row before: each row goes to `sink`, and then leads to others.
    fn follow(&mut self, p: &CtePlan, sink: Sink) -> Res<bool> {
        let (c, l) = p.chain().expect("checked");
        let mut queue = std::collections::VecDeque::new();
        for (_, c) in &p.first { self.core(c, &mut |_, r| { queue.extend(r.iter().cloned()); Ok(true) })?; }
        let mut row = vec![Null; l.width];
        'rows: while !queue.is_empty() {
            for (x, v) in row.iter_mut().zip(queue.drain(..l.width)) { *x = v }
            self.c.tick()?;
            if !sink(self, &row)? { return Ok(false) }
            self.regs[l.base..l.base + l.width].swap_with_slice(&mut row);
            self.to_reals(l);
            self.regs[l.base + l.width] = Int(1);
            for x in c.pre.iter().chain(&l.on).chain(&l.tests) { if !self.holds(x)? { continue 'rows } }
            for x in &c.out { let v = self.eval(x)?; queue.push_back(v) }
        }
        Ok(true)
    }
    fn cte(&mut self, id: usize) -> Res<Rc<Vec<Row>>> {
        if let Some(r) = self.ctes.get(&id) { return Ok(r.clone()) }
        let Some(p) = self.plans.iter().find(|p| p.id == id).cloned() else { return fail("a WITH query has no plan") };
        let mut out: Vec<Row> = vec![];
        if p.chain().is_some() {
            self.follow(&p, &mut |_, r| { out.push(r.into()); if out.len() > 100_000_000 { return fail("a recursive query made too many rows") } Ok(true) })?;
            let r = Rc::new(out);
            self.ctes.insert(id, r.clone());
            return Ok(r);
        }
        for (_, c) in &p.first { self.core(c, &mut |_, r| { out.push(r.into()); Ok(true) })?; }
        if !p.step.is_empty() {
            let all = p.step.iter().all(|s| s.0 == Compound::UnionAll);
            let limit = self.number(&p.limit)?.filter(|n| *n >= 0).map_or(usize::MAX, |n| n as usize);
            let skip = self.number(&p.offset)?.unwrap_or(0).max(0) as usize;
            let key = |r: &[Cell]| { let mut k = vec![]; for (c, l) in r.iter().zip(&p.colls) { hash_key(c, *l, &mut k) } k };
            let mut seen = HashSet::new();
            if !all { out.retain(|r| seen.insert(key(r))) }
            let mut queue = std::mem::take(&mut out);
            let mut i = 0;
            // each row is taken from the queue in turn, and what it leads to goes in
            loop {
                self.c.tick()?;
                let r = if p.order.is_empty() { let Some(r) = queue.get(i).cloned() else { break }; i += 1; if i > 4096 && i * 2 > queue.len() { queue.drain(..i); i = 0 } r } else {
                    let Some(k) = (0..queue.len()).min_by(|a, b| p.order.iter().map(|o| sort_cmp(&queue[*a][o.x], &queue[*b][o.x], o.desc, o.first, o.coll)).find(|o| o.is_ne()).unwrap_or(a.cmp(b))) else { break };
                    queue.remove(k)
                };
                out.push(r.clone());
                if out.len() >= limit.saturating_add(skip) { break }
                self.ctes.insert(id, Rc::new(vec![r]));
                for (_, c) in &p.step { self.core(c, &mut |_, r| { if all || seen.insert(key(r)) { queue.push(r.into()) } Ok(true) })?; }
                if out.len() > 100_000_000 { return fail("a recursive query made too many rows") }
            }
            out.drain(..skip.min(out.len()));
        }
        let r = Rc::new(out);
        self.ctes.insert(id, r.clone());
        Ok(r)
    }
    fn read_hash(&mut self, l: &Level, keys: &[(usize, X, Option<Aff>, Collation)], f: Go) -> Res<bool> {
        let h = match self.hashes.get(&l.id) { Some(h) => h.clone(), None => {
            let mut h = Hash { table: if let Source::Table(t) = &l.src { Some((t.db, t.root)) } else { None }, rows: vec![], index: HashMap::new() };
            let (b, w) = (l.base, l.width);
            let plain = Level { id: l.id, hint: l.hint.clone(), src: l.src.clone(), base: b, width: w, access: Access::Scan(false), left: false, right: false, on: vec![], tests: vec![], need: l.need.clone(), made: vec![], defaults: vec![], slots: vec![], reals: l.reals.clone(), quick: vec![] };
            let mut plain = plain;
            plain.fill_slots();
            let keep = self.regs[b..=b + w].to_vec();
            let whole = if let Source::Table(t) = &l.src { Some(t.clone()) } else { None };
            let mut add = |run: &mut Run| { let r: Row = run.regs[b..=b + w].into(); let mut k = vec![]; for (c, _, a, l) in keys { let v = soften(r[*c].clone(), *a); if matches!(v, Null) { return Ok(true) } hash_key(&v, *l, &mut k) } h.index.entry(k).or_default().push(h.rows.len() as u32); h.rows.push(r); Ok(true) };
            if let Some(t) = whole { self.scan(l, &plain.slots, &t, &mut add)?; } else { self.read(&plain, &mut add)?; }
            self.regs[b..=b + w].clone_from_slice(&keep);
            let h = Rc::new(h);
            let fixed = match &l.src { Source::Query(q) => q.steady && q.outer.is_empty(), Source::Cte(id) => !self.plans.iter().any(|p| p.id == *id && !p.step.is_empty()), _ => true };
            if fixed { self.hashes.insert(l.id, h.clone()); }
            h
        } };
        let mut k = vec![];
        for (_, x, a, l) in keys { let v = self.eval(x)?; let v = soften(v, *a); if matches!(v, Null) { return Ok(true) } hash_key(&v, *l, &mut k) }
        let Some(v) = h.index.get(&k) else { return Ok(true) };
        for i in v { self.regs[l.base..=l.base + l.width].clone_from_slice(&h.rows[*i as usize]); if !f(self)? { return Ok(false) } }
        Ok(true)
    }

    // ---- tables ----

    /// Fills the registers from a record whose columns `layout` has found.
    #[inline(always)]
    pub fn unpack(regs: &mut [Cell], slots: &[(usize, bool)], b: &[u8], lay: &[(u64, u32)]) {
        for ((c, real), at) in slots.iter().zip(lay) {
            if *c == usize::MAX { continue }
            let d = body(b, *at);
            regs[*c] = match whole_number(at.0, d) { Some(i) => if *real { Real(i as f64) } else { Int(i) }, None => value(at.0, d) };
        }
    }
    /// What the quick tests compare with.
    pub fn quick(&mut self, l: &Level) -> Res<Vec<Cell>> { l.quick.iter().map(|q| { let v = self.eval(&q.with)?; Ok(soften(v, q.aff)) }).collect() }
    /// Does a record pass the quick tests? Those that cannot be told from it go to `open`.
    #[inline(always)]
    pub fn passes(l: &Level, with: &[Cell], case: bool, b: &[u8], lay: &[(u64, u32)], open: &mut Vec<u32>) -> bool {
        for (k, (q, w)) in l.quick.iter().zip(with).enumerate() {
            let Some(at) = lay.get(q.at) else { open.push(k as u32); continue };
            let d = body(b, *at);
            let y = match (q.op, w) {
                (Some(_), _) if at.0 == 0 => Some(false),
                (Some(op), Int(w)) => match whole_number(at.0, d) { Some(v) => Some(holds(op, v.cmp(w))), None => None },
                (Some(op), Text(w)) if at.0 >= 13 && at.0 & 1 == 1 && q.aff != Some(Aff::Numeric) => Some(holds(op, d.cmp(w))),
                (None, Text(w)) if at.0 >= 13 && at.0 & 1 == 1 && !case => like_plain(w, until_nul(d)),
                _ => None,
            };
            match y { Some(true) => {} Some(false) => return false, None => open.push(k as u32) }
        }
        true
    }
    pub fn settle_open(&mut self, l: &Level, open: &[u32]) -> Res<bool> { for k in open { if !self.holds(&l.quick[*k as usize].all)? { return Ok(false) } } Ok(true) }
    /// After a record of a table: what it does not say itself.
    pub fn complete(&mut self, l: &Level, slots: &[(usize, bool)], t: &Table, seen: usize, rowid: i64) -> Res<()> {
        for (c, _) in &slots[seen..] { if *c != usize::MAX { let v = match l.defaults.iter().find(|d| d.0 == *c) { Some((_, x)) => self.eval(x)?, None => Null }; self.regs[l.base + c] = v } }
        if t.clustered.is_none() { self.regs[l.base + l.width] = Int(rowid); if let Some(a) = t.alias { self.regs[l.base + a] = Int(rowid) } }
        for (c, x) in &l.made { if l.need[*c] { let v = self.eval(x)?; self.regs[l.base + c] = v } }
        Ok(())
    }
    /// Brings in the row with this id, if it passes the quick tests.
    pub fn fetch(&mut self, l: &Level, slots: &[(usize, bool)], t: &Table, id: i64, with: &[Cell]) -> Res<Option<bool>> { self.fetch_from(l, slots, t, id, with, None) }
    /// The same, if its place may be known already.
    fn fetch_from(&mut self, l: &Level, slots: &[(usize, bool)], t: &Table, id: i64, with: &[Cell], from: Option<&(Rc<crate::sqlite::Node>, usize)>) -> Res<Option<bool>> {
        let (mut lay, mut open) = (std::mem::take(&mut self.b.lay), std::mem::take(&mut self.b.open));
        open.clear();
        let case = self.c.world.case;
        let most = l.quick.iter().map(|q| q.at + 1).max().unwrap_or(0).max(slots.len());
        if lay.len() < most { lay.resize(most, (0, 0)) }
        let (b, regs) = (l.base, &mut self.regs);
        let look = |d: &[u8]| { let n = layout(d, &mut lay[..most])?; let lay = &lay[..n]; if !l.quick.is_empty() && !Self::passes(l, with, case, d, lay, &mut open) { return Ok(None) } Self::unpack(&mut regs[b..], slots, d, lay); Ok(Some(n)) };
        let file = &mut self.c.dbs[t.db].file;
        let r = match from { Some((n, i)) => file.see(n, *i, look).map(Some), None => file.look_up(t.root, id, look) };
        self.b.lay = lay;
        let n = match r? { None => { self.b.open = open; return Ok(None) } Some(None) => { self.b.open = open; return Ok(Some(false)) } Some(Some(n)) => n };
        self.complete(l, slots, t, n.min(slots.len()), id)?;
        let ok = open.is_empty() || self.settle_open(l, &open)?;
        self.b.open = open;
        Ok(Some(ok))
    }
    fn scan(&mut self, l: &Level, slots: &[(usize, bool)], t: &Rc<Table>, f: Go) -> Res<bool> { self.walk(l, slots, t, None, None, false, f) }
    /// Rows by id, from one to another, or all of a clustered table.
    #[allow(clippy::too_many_arguments)]
    fn walk(&mut self, l: &Level, slots: &[(usize, bool)], t: &Rc<Table>, lo: Option<i64>, hi: Option<i64>, rev: bool, f: Go) -> Res<bool> {
        let mut cur = Cursor::new();
        {
            let file = &mut self.c.dbs[t.db].file;
            match (rev, lo, hi) {
                (false, Some(a), _) => cur.seek_row(file, t.root, a)?,
                (false, None, _) => cur.first(file, t.root)?,
                (true, _, None) => cur.last(file, t.root)?,
                (true, _, Some(b)) => { cur.seek_row(file, t.root, b)?; if !cur.valid() { cur.last(file, t.root)? } else if cur.rowid() > b { cur.prev(file)? } }
            }
        }
        let with = self.quick(l)?;
        let (mut open, case) = (vec![], self.c.world.case);
        let first = l.quick.iter().map(|q| q.at + 1).max().unwrap_or(0);
        let mut lay = vec![(0, 0); first.max(slots.len())];
        if !rev && self.bar.as_ref().is_some_and(|b| b.level == l.id) {
            while let Some((mut n, mut i)) = cur.leaf() {
                let end = match hi { Some(h) => n.upto(h)?, None => n.len() };
                let from = i;
                self.c.stopped()?;
                let quick = match &mut self.bar { Some(b) => b.read(&n, i, end)?, None => false };
                loop {
                    if let (true, Some(b)) = (quick, &self.bar) { i = from + b.next(i - from) }
                    if i >= end { break }
                    let (id, at) = (n.id(i)?, (n, i));
                    if self.fetch_from(l, slots, t, id, &with, Some(&at))? == Some(true) && !f(self)? { return Ok(false) }
                    (n, _) = at;
                    i += 1;
                }
                if end < n.len() { break }
                cur.next_leaf(&mut self.c.dbs[t.db].file)?;
            }
            return Ok(true);
        }
        if !rev && self.groups.as_ref().is_some_and(|g| g.for_level(l)) {
            while let Some((mut n, mut i)) = cur.leaf() {
                let end = match hi { Some(h) => n.upto(h)?, None => n.len() };
                if i < end && self.by_page(l, &with, &n, i, end)? { i = end }
                while i < end {
                    let id = n.id(i)?;
                    let at = (n, i);
                    if self.fetch_from(l, slots, t, id, &with, Some(&at))? == Some(true) && !f(self)? { return Ok(false) }
                    (n, _) = at;
                    i += 1;
                }
                if end < n.len() { break }
                cur.next_leaf(&mut self.c.dbs[t.db].file)?;
            }
            return Ok(true);
        }
        while cur.valid() {
            let (b, regs, mut hit, mut over) = (l.base, &mut self.regs, None, false);
            let file = &self.c.dbs[t.db].file;
            if rev {
                hit = cur.row(file, |id, d| {
                    if lo.is_some_and(|a| id < a) { over = true; return Ok(None) }
                    let n = layout(d, &mut lay)?;
                    open.clear();
                    if !Self::passes(l, &with, case, d, &lay[..n], &mut open) { return Ok(None) }
                    Self::unpack(&mut regs[b..], slots, d, &lay[..n]);
                    Ok(Some((id, n)))
                })?;
            } else {
                // on to the next row that passes
                cur.run(file, |id, d| {
                    if hi.is_some_and(|b| id > b) { over = true; return Ok(false) }
                    let mut n = 0;
                    if first > 0 { open.clear(); n = layout(d, &mut lay[..first])?; if !Self::passes(l, &with, case, d, &lay[..n], &mut open) { return Ok(true) } }
                    if n < lay.len() { n = layout(d, &mut lay)? }
                    Self::unpack(&mut regs[b..], slots, d, &lay[..n]);
                    hit = Some((id, n));
                    Ok(false)
                })?;
            }
            if over { break }
            let (shape, mut moved) = (file.shape, false);
            if let Some((id, n)) = hit {
                self.complete(l, slots, t, n.min(slots.len()), id)?;
                if (open.is_empty() || self.settle_open(l, &open)?) && !f(self)? { return Ok(false) }
                // rows were written that made others go to other pages
                if self.changing && !rev && t.clustered.is_none() && self.c.dbs[t.db].file.shape != shape { moved = true; if id == i64::MAX { break } cur.seek_row(&mut self.c.dbs[t.db].file, t.root, id + 1)? }
            }
            if moved { continue }
            let file = &mut self.c.dbs[t.db].file;
            if rev { cur.prev(file)? } else { cur.next(file)? }
        }
        Ok(true)
    }
    /// Gives rows of a page to the query that groups them, if it can take them all at once.
    fn by_page(&mut self, l: &Level, with: &[Cell], n: &crate::sqlite::Node, a: usize, b: usize) -> Res<bool> {
        self.c.stopped()?;
        let Some(mut g) = self.groups.take() else { return Ok(false) };
        let r = g.eat(l, with, self.c.world.case, n, a, b);
        self.groups = Some(g);
        r
    }
    /// The row ids between which to look. `None`: there can be no row.
    #[allow(clippy::type_complexity)]
    fn edges(&mut self, lo: &Option<(X, bool)>, hi: &Option<(X, bool)>) -> Res<Option<(Option<i64>, Option<i64>)>> {
        // the tests still see every row, so an edge may be a little wide
                let mut edge = |x: &Option<(X, bool)>, up: bool| -> Res<Option<Option<i64>>> {
                    let Some((x, _)) = x else { return Ok(Some(None)) };
                    Ok(match soften(self.eval(x)?, Some(Aff::Numeric)) { Null => None, Int(i) => Some(Some(i)), Real(r) => Some(if up { if r >= 9.3e18 { return Ok(None) } (r > -9.2e18).then(|| r.floor() as i64) } else { if r < -9.3e18 { return Ok(None) } (r < 9.2e18).then(|| r.ceil() as i64) }), _ => if up { None } else { Some(None) } })
                };
                let (Some(a), Some(b)) = (edge(lo, true)?, edge(hi, false)?) else { return Ok(None) };
                Ok(Some((a, b)))
    }
    #[allow(clippy::type_complexity)]
    pub fn bounds(&mut self, l: &Level) -> Res<Option<(Option<i64>, Option<i64>)>> { if let Access::RowidRange(lo, hi, _) = &l.access { self.edges(lo, hi) } else { Ok(Some((None, None))) } }
    /// If a query only takes columns out of a table, hands over records made straight from those
    /// of the table. `false`: it is not such a query.
    pub fn records(&mut self, s: &Sel, aff: &[Aff], f: &mut dyn FnMut(&mut Run, &[u8]) -> Res<()>) -> Res<bool> {
        let Body::Core(c) = &s.body else { return Ok(false) };
        let [l] = &c.levels[..] else { return Ok(false) };
        let Source::Table(t) = &l.src else { return Ok(false) };
        if c.group.is_some() || !c.wins.is_empty() || c.distinct || !c.extra.is_empty() || !s.order.is_empty() || s.limit.is_some() || s.offset.is_some() || c.values.is_some() || t.clustered.is_some() || t.generated() || l.left || l.right || !matches!(l.access, Access::Scan(false)) { return Ok(false) }
        // where each column is: a place in the record, or the row id
        let mut from = vec![];
        for (x, a) in c.out.iter().zip(aff) {
            let X::Reg(r) = x else { return Ok(false) };
            let Some(k) = r.checked_sub(l.base).filter(|k| *k <= l.width) else { return Ok(false) };
            if k == l.width || Some(k) == t.alias { from.push(None) } else { let Some(p) = t.stored.iter().position(|c| *c == k).filter(|_| t.cols[k].aff == *a) else { return Ok(false) }; from.push(Some(p)) }
        }
        for x in &c.pre { if !self.holds(x)? { return Ok(true) } }
        let (with, n) = (self.quick(l)?, t.stored.len());
        let (mut cur, mut lay, mut open, mut out) = (Cursor::new(), vec![(0, 0); n], vec![], vec![]);
        cur.first(&mut self.c.dbs[t.db].file, t.root)?;
        // columns that stay beside each other are copied together
        let mut runs: Vec<Option<(usize, usize)>> = vec![];
        for p in &from { match (p, runs.last_mut()) { (Some(p), Some(Some((_, y)))) if *y == *p => *y += 1, (Some(p), _) => runs.push(Some((*p, p + 1))), (None, _) => runs.push(None) } }
        let bare = l.quick.is_empty() && l.tests.is_empty() && l.on.is_empty();
        while let Some((leaf, _)) = cur.leaf() {
            for i in 0..leaf.len() {
                let (id, whole);
                let rec = match leaf.cell(i)? { Some(r) => { id = r.0; r.1 } None => { id = leaf.id(i)?; whole = self.c.dbs[t.db].file.get(t.root, id)?.unwrap_or_default(); &whole } };
                let k = layout(rec, &mut lay)?;
                if bare && k == n { out.clear(); if crate::sqlite::copy_runs(rec, &lay, &runs, id, &mut out) { f(self, &out)?; continue } }
                open.clear();
                if !Self::passes(l, &with, self.c.world.case, rec, &lay[..k], &mut open) { continue }
                if !open.is_empty() || !l.tests.is_empty() || !l.on.is_empty() || k < n {
                    Self::unpack(&mut self.regs[l.base..], &l.slots, rec, &lay[..k.min(l.slots.len())]);
                    self.complete(l, &l.slots, t, k.min(l.slots.len()), id)?;
                    if !self.settle_open(l, &open)? { continue }
                    let mut pass = true;
                    for x in l.on.iter().chain(&l.tests) { if pass && !self.holds(x)? { pass = false } }
                    if !pass { continue }
                }
                out.clear();
                if k < n { let v: Vec<Cell> = c.out.iter().map(|x| self.eval(x)).collect::<Res<_>>()?; crate::sqlite::encode_into(v.iter(), false, &mut out) } else {
                    let rowid = Int(id);
                    crate::sqlite::compose(rec, &lay, from.iter().map(|p| match p { Some(p) => crate::sqlite::Piece::Column(*p), None => crate::sqlite::Piece::Value(&rowid) }), false, &mut out);
                }
                f(self, &out)?;
            }
            cur.next_leaf(&mut self.c.dbs[t.db].file)?;
        }
        Ok(true)
    }
    fn read_table(&mut self, l: &Level, t: &Rc<Table>, f: Go) -> Res<bool> {
        match &l.access {
            Access::Scan(rev) => self.walk(l, &l.slots, t, None, None, *rev, f),
            Access::Rowid(x) => { let c = self.eval(x)?; match as_rowid(&c) { Some(id) => { let w = self.quick(l)?; if self.fetch(l, &l.slots, t, id, &w)? == Some(true) { f(self) } else { Ok(true) } } None => Ok(true) } }
            Access::RowidIn(v, q) => {
                let mut ids = vec![];
                for x in v { let c = self.eval(x)?; ids.extend(as_rowid(&c)) }
                if let Some(q) = q { ids.extend(self.rows(q, None)?.iter().filter_map(|r| as_rowid(&r[0]))) }
                ids.sort_unstable();
                ids.dedup();
                let w = self.quick(l)?;
                for id in ids { if self.fetch(l, &l.slots, t, id, &w)? == Some(true) && !f(self)? { return Ok(false) } }
                Ok(true)
            }
            Access::RowidRange(lo, hi, rev) => {
                let Some((a, b)) = self.edges(lo, hi)? else { return Ok(true) };
                self.walk(l, &l.slots, t, a, b, *rev, f)
            }
            Access::Index { ix, eq, lo, hi, rev, covers } => {
                let mut keys: Vec<Vec<Cell>> = vec![vec![]];
                for p in eq {
                    match p {
                        Probe::One(x, a, null) => { let v = self.eval(x)?; let v = soften(v, *a); if matches!(v, Null) && !null { return Ok(true) } for k in &mut keys { k.push(v.clone()) } }
                        Probe::Many(v, q, a) => {
                            let mut m = vec![];
                            for x in v { let c = self.eval(x)?; m.push(soften(c, *a)) }
                            if let Some(q) = q { m.extend(self.rows(q, None)?.iter().map(|r| soften(r[0].clone(), *a))) }
                            m.retain(|c| !matches!(c, Null));
                            let coll = ix.parts[keys[0].len()].collation;
                            m.sort_by(|a, b| compare(a, b, coll));
                            m.dedup_by(|a, b| compare(a, b, coll).is_eq());
                            keys = keys.iter().flat_map(|k| m.iter().map(move |c| { let mut k = k.clone(); k.push(c.clone()); k })).collect();
                            if keys.is_empty() { return Ok(true) }
                        }
                    }
                }
                let mut bound = |x: &Option<(X, bool, Option<Aff>)>| -> Res<Option<Option<(Cell, bool)>>> { let Some((x, y, a)) = x else { return Ok(Some(None)) }; let v = soften(self.eval(x)?, *a); Ok(if matches!(v, Null) { None } else { Some(Some((v, *y))) }) };
                let (Some(lo), Some(hi)) = (bound(lo)?, bound(hi)?) else { return Ok(true) };
                for k in keys { if !self.walk_index(l, t, ix, k, &lo, &hi, *rev, *covers, f)? { return Ok(false) } }
                Ok(true)
            }
            Access::Hash(_) => unreachable!(),
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn walk_index(&mut self, l: &Level, t: &Rc<Table>, ix: &Rc<Index>, key: Vec<Cell>, lo: &Option<(Cell, bool)>, hi: &Option<(Cell, bool)>, rev: bool, covers: bool, f: Go) -> Res<bool> {
        let n = key.len();
        let parts = ix.parts.clone();
        let desc = parts.get(n).is_some_and(|p| p.desc);
        // where the walk starts and ends, in the order of the index
        let (a, b) = if desc { (hi, lo) } else { (lo, hi) };
        let with = |x: &Option<(Cell, bool)>| { let mut k = key.clone(); k.extend(x.iter().map(|x| x.0.clone())); k };
        let (start, end) = (with(a), with(b));
        // a bound leaves NULL out, which comes first or, descending, last
        let null = a.is_none() && b.is_some() && !desc;
        let null_end = b.is_none() && a.is_some() && desc;
        let mut cur = Cursor::new();
        {
            let file = &mut self.c.dbs[t.db].file;
            if !rev {
                if start.is_empty() && !null { cur.first(file, ix.root)? } else { let mut s = start.clone(); if null { s.push(Null) } cur.seek_key(file, ix.root, &s, &parts, null || a.as_ref().is_some_and(|x| !x.1))? }
            } else {
                if end.is_empty() { cur.last(file, ix.root)? } else { cur.seek_key(file, ix.root, &end, &parts, b.as_ref().is_none_or(|x| x.1))?; if cur.valid() { cur.prev(file)? } else { cur.last(file, ix.root)? } }
            }
        }
        let cluster = t.clustered.as_ref().is_some_and(|c| Rc::ptr_eq(c, ix));
        // going the other way, the other side is the one to stop at
        let (stop, stop_in) = if rev { (&start, a) } else { (&end, b) };
        let with = self.quick(l)?;
        let (mut open, case) = (vec![], self.c.world.case);
        let mut lay = vec![(0, 0); l.quick.iter().map(|q| q.at + 1).max().unwrap_or(0).max(l.slots.len())];
        // mostly the numbers beside the keys tell where to stop, and nothing changes meanwhile
        if !rev && !null_end && !self.changing && t.clustered.is_none() && stop_in.as_ref().is_none_or(|x| x.1) {
            let all = ix.cols.len();
            if lay.len() < all { lay.resize(all, (0, 0)) }
            let (mut ids, mut places): (Vec<i64>, Vec<Option<(Rc<crate::sqlite::Node>, usize)>>) = (vec![], vec![]);
            let mut ahead = 4;
            while cur.valid() {
                let Some((node, mut i, end)) = cur.stretch(stop, &parts)? else { break };
                let more = end == node.len() || !node.is_leaf() && end > i;
                if covers && end > i && self.groups.as_ref().is_some_and(|g| g.for_level(l)) && self.by_page(l, &with, &node, i, end)? { i = end }
                let from = i;
                let quick = match &mut self.bar { Some(b) if covers && b.level == l.id => b.read(&node, i, end)?, _ => false };
                while i < end {
                    if let (true, Some(b)) = (quick, &self.bar) { i = from + b.next(i - from); if i >= end { break } }
                    if covers {
                        let mut rowid = 0;
                        open.clear();
                        let regs = &mut self.regs;
                        let n = self.c.dbs[t.db].file.see(&node, i, |d| {
                            let n = layout(d, &mut lay)?;
                            if n > 0 { rowid = whole_number(lay[n - 1].0, body(d, lay[n - 1])).unwrap_or(0) }
                            if !Self::passes(l, &with, case, d, &lay[..n], &mut open) { return Ok(false) }
                            Self::unpack(&mut regs[l.base..], &l.slots, d, &lay[..n]);
                            Ok(true)
                        })?;
                        i += 1;
                        if !n { continue }
                        self.regs[l.base + l.width] = Int(rowid);
                        if let Some(a) = t.alias { self.regs[l.base + a] = Int(rowid) }
                        if (open.is_empty() || self.settle_open(l, &open)?) && !f(self)? { return Ok(false) }
                        continue;
                    }
                    // some rows at a time; the first few alone, as they may be all that is wanted
                    let to = end.min(i + ahead);
                    ahead = (ahead * 2).min(32);
                    ids.clear();
                    let file = &mut self.c.dbs[t.db].file;
                    for k in i..to { ids.push(file.see(&node, k, last)?.unwrap_or(0)) }
                    i = to;
                    file.look_up_all(t.root, &ids, &mut places)?;
                    for (id, p) in ids.iter().zip(&places) {
                        if p.is_none() { return Err(Fault { code: 11, message: format!("database disk image is malformed: index {} has a row that is not in the table", ix.name), how: None }.into()) }
                        if self.fetch_from(l, &l.slots, t, *id, &with, p.as_ref())? == Some(true) && !f(self)? { return Ok(false) }
                    }
                }
                if !more { return Ok(true) }
                cur.skip_to(end - 1);
                cur.next(&mut self.c.dbs[t.db].file)?;
            }
            if !cur.valid() { return Ok(true) }
        }
        while cur.valid() {
            let (base, regs, w) = (l.base, &mut self.regs, l.width);
            let cmp = |d: &[u8], k: &[Cell]| crate::sqlite::compare_start(d, k, &parts);
            let mut rowid = 0;
            let mut pk: Vec<Cell> = vec![];
            let got = cur.with(&self.c.dbs[t.db].file, |d| {
                if !stop.is_empty() { let o = cmp(d, stop)?; let past = if rev { o.is_lt() || (o.is_eq() && stop_in.as_ref().is_some_and(|x| !x.1)) } else { o.is_gt() || (o.is_eq() && stop_in.as_ref().is_some_and(|x| !x.1)) }; if past { return Ok(None) } }
                if (null && rev) || (null_end && !rev) { let mut nk = key.clone(); nk.push(Null); if cmp(d, &nk)?.is_eq() { return Ok(None) } }
                if covers { let n = layout(d, &mut lay)?; open.clear(); if !Self::passes(l, &with, case, d, &lay[..n], &mut open) { return Ok(Some(usize::MAX)) } Self::unpack(&mut regs[base..], &l.slots, d, &lay[..n]); let n = n.min(l.slots.len()); if !cluster && t.clustered.is_none() { if let Some(i) = last(d)? { rowid = i } } return Ok(Some(n)) }
                if t.clustered.is_none() { if let Some(i) = last(d)? { rowid = i } } else { let all = crate::sqlite::decode(d)?; let c = t.clustered.as_ref().expect("checked"); for (k, _) in &c.cols { let at = ix.cols.iter().position(|(q, _)| matches!((k, q), (super::schema::Key::Col(x), super::schema::Key::Col(y)) if x == y)); pk.push(at.and_then(|i| all.get(i).cloned()).unwrap_or(Null)) } }
                Ok(Some(0))
            })?;
            let Some(seen) = got else { break };
            if seen == usize::MAX {} else if covers {
                if cluster { self.complete(l, &l.slots, t, seen, 0)? } else { if t.clustered.is_none() { self.regs[base + w] = Int(rowid); if let Some(a) = t.alias { self.regs[base + a] = Int(rowid) } } }
                if (open.is_empty() || self.settle_open(l, &open)?) && !f(self)? { return Ok(false) }
            } else if t.clustered.is_none() { match self.fetch(l, &l.slots, t, rowid, &with)? { None => return Err(Fault { code: 11, message: format!("database disk image is malformed: index {} has a row that is not in the table", ix.name), how: None }.into()), Some(y) => if y && !f(self)? { return Ok(false) } } }
            else {
                let c = t.clustered.as_ref().expect("checked");
                let mut at = Cursor::new();
                at.seek_key(&mut self.c.dbs[t.db].file, t.root, &pk, &c.parts, false)?;
                if !at.valid() { break }
                let regs = &mut self.regs;
                let mut n = 0;
                let ok = at.with(&self.c.dbs[t.db].file, |d| { n = layout(d, &mut lay)?; open.clear(); if !Self::passes(l, &with, case, d, &lay[..n], &mut open) { return Ok(false) } Self::unpack(&mut regs[base..], &l.slots, d, &lay[..n]); Ok(true) })?;
                if ok { self.complete(l, &l.slots, t, n.min(l.slots.len()), 0)? }
                if ok && self.settle_open(l, &open)? && !f(self)? { return Ok(false) }
            }
            let file = &mut self.c.dbs[t.db].file;
            if rev { cur.prev(file)? } else { cur.next(file)? }
        }
        Ok(true)
    }

    // ---- window functions ----

    fn window(&mut self, w: &Win, keep: &[usize], rows: &[Cell], n: usize) -> Res<(Vec<Cell>, Vec<u32>)> {
        let (np, na) = (w.partition.len(), w.args.len());
        let by = w.partition.iter().map(|p| (false, true, p.1)).chain(w.order.iter().map(|o| (o.1, o.2, o.3))).enumerate().map(|(i, o)| (i, o.0, o.1, o.2)).collect();
        // what they are divided and sorted by, and the arguments
        let (mut keys, mut args, mut pass, mut offs, mut key) = (Sorter::new(by), Vec::with_capacity(n * na), vec![], vec![], vec![]);
        let moving = [&w.from, &w.to].iter().any(|e| matches!(e, End::Before(_) | End::After(_)));
        for i in 0..n {
            for (k, v) in keep.iter().zip(&rows[i * keep.len()..]) { self.regs[*k] = v.clone() }
            key.clear();
            for x in w.partition.iter().map(|p| &p.0).chain(w.order.iter().map(|o| &o.0)) { let v = match self.peek(x) { Some(v) => v.clone(), None => self.eval(x)? }; key.push(v) }
            let m = if key.is_empty() { 0 } else { keys.mark(&key) };
            keys.push(m, &key);
            for x in &w.args { let v = self.eval(x)?; args.push(v) }
            if moving { offs.push((match &w.from { End::Before(x) | End::After(x) => Some(self.eval(x)?), _ => None }, match &w.to { End::Before(x) | End::After(x) => Some(self.eval(x)?), _ => None })) }
            if let Some(f) = &w.filter { pass.push(self.holds(f)?) }
        }
        if !keys.by.is_empty() { keys.sort() }
        let order: Vec<u32> = keys.at.iter().map(|x| x.1).collect();
        let args = |i: u32| &args[i as usize * na..][..na];
        let passes = |i: u32| pass.is_empty() || pass[i as usize];
        let same = |a: u32, b: u32, r: std::ops::Range<usize>| { let (a, b) = (keys.row(a), keys.row(b)); r.into_iter().all(|k| match (&a[k], &b[k]) { (Int(x), Int(y)) => x == y, (x, y) => compare(x, y, keys.by[k].3).is_eq() }) };
        let no = w.order.len();
        let ord0 = |i: u32| &keys.row(i)[np];
        let mut out = vec![Null; n];
        let mut s = 0;
        while s < n {
            let mut e = s + 1;
            while e < n && same(order[e - 1], order[e], 0..np) { e += 1 }
            let p = &order[s..e];
            let m = p.len();
            s = e;
            // peers: where each row's run of equals starts and ends, and its number
            let (mut start, mut end, mut group) = (vec![0; m], vec![m; m], vec![0; m]);
            for i in 1..m { let same = same(p[i], p[i - 1], np..np + no); start[i] = if same { start[i - 1] } else { i }; group[i] = group[i - 1] + !same as usize }
            for i in (0..m.saturating_sub(1)).rev() { end[i] = if group[i] == group[i + 1] { end[i + 1] } else { i + 1 } }
            let groups = group[m - 1] + 1;
            let first: Vec<usize> = (0..m).filter(|i| start[*i] == *i).collect();
            let edge = |i: usize, e: &End, off: &Option<Cell>, last: bool| -> Res<usize> {
                let (fwd, k) = match e { End::Start => return Ok(0), End::End => return Ok(m), End::Current => return Ok(match w.unit { Unit::Rows => i + last as usize, _ => if last { end[i] } else { start[i] } }), End::Before(_) => (false, off), End::After(_) => (true, off) };
                let k = k.as_ref().expect("evaluated");
                let what = if last { "ending" } else { "starting" };
                if w.unit == Unit::Range {
                    let (Int(_) | Real(_)) = k else { return fail(format!("frame {what} offset must be a non-negative number")) };
                    if to_real(k) < 0.0 { return fail(format!("frame {what} offset must be a non-negative number")) }
                    let x = ord0(p[i]);
                    if !matches!(x, Int(_) | Real(_)) { return Ok(if last { end[i] } else { start[i] }) }
                    let (desc, lim) = (w.order[0].1, binary(if fwd != w.order[0].1 { Op::Add } else { Op::Sub }, x, k));
                    let before = |j: usize| { let v = ord0(p[j]); if matches!(v, Null) { return w.order[0].2 } let o = compare(v, &lim, Collation::Binary); let o = if desc { o.reverse() } else { o }; o.is_lt() || (last && o.is_eq()) };
                    let (mut a, mut b) = (0, m);
                    while a < b { let c = (a + b) / 2; if before(c) { a = c + 1 } else { b = c } }
                    return Ok(a);
                }
                let k = match apply(k.clone(), Aff::Numeric) { Int(k) if k >= 0 => k as usize, _ => return fail(format!("frame {what} offset must be a non-negative integer")) };
                Ok(if w.unit == Unit::Rows { if fwd { i.saturating_add(k).saturating_add(last as usize).min(m) } else { (i + last as usize).saturating_sub(k) } } else { let g = if fwd { group[i].saturating_add(k).saturating_add(last as usize) } else if group[i] + last as usize >= k { group[i] + last as usize - k } else { 0 }; if g >= groups { m } else { first[g] } })
            };
            let grows = matches!(w.from, End::Start) && w.exclude == Exclude::None;
            // a frame that moves keeps its values sorted, and takes the last of the largest
            let sorts = !grows && w.exclude == Exclude::None && matches!(w.agg, Some(Agg::Min | Agg::Max));
            let (mut acc, mut done) = (w.agg.map(|a| Acc::new(a, false)), 0);
            let mut last: Option<(usize, usize, Cell)> = None;
            // for a frame that moves: where it starts and ends, and for MIN and MAX the rows that could be next
            let slides = !grows && w.exclude == Exclude::None && matches!(w.agg, Some(Agg::Sum | Agg::Total | Agg::Avg | Agg::Count));
            let (mut from, mut to, mut line) = (0, 0, std::collections::VecDeque::new());
            for i in 0..m {
                let me = p[i];
                let off = |last: bool| -> &Option<Cell> { if moving { let o = &offs[me as usize]; if last { &o.1 } else { &o.0 } } else { &None } };
                let arg = |k: usize| args(me).get(k).cloned().unwrap_or(Null);
                out[me as usize] = match &w.name[..] {
                    "row_number" => Int(i as i64 + 1), "rank" => Int(start[i] as i64 + 1), "dense_rank" => Int(group[i] as i64 + 1),
                    "percent_rank" => Real(if m > 1 { start[i] as f64 / (m - 1) as f64 } else { 0.0 }), "cume_dist" => Real(end[i] as f64 / m as f64),
                    "ntile" => { let k = to_int(&arg(0)); if k <= 0 { return fail("argument of ntile must be a positive integer") } let (k, q, r) = (k as usize, m / k as usize, m % k as usize); Int(if i < r * (q + 1) { i / (q + 1) } else { r + (i - r * (q + 1)) / q.max(1) } as i64 + 1) }
                    "lag" | "lead" => { let k = if args(me).len() > 1 { to_int(&arg(1)) } else { 1 }; let j = if w.name == "lag" { i as i64 - k } else { i as i64 + k }; if (0..m as i64).contains(&j) { args(p[j as usize])[0].clone() } else { arg(2) } }
                    name => {
                        let (a, b) = (edge(i, &w.from, off(false), false)?, edge(i, &w.to, off(true), true)?);
                        let b = b.max(a);
                        let inside = |j: &usize| match w.exclude { Exclude::None => true, Exclude::Current => *j != i, Exclude::Group => group[*j] != group[i], Exclude::Ties => *j == i || group[*j] != group[i] };
                        match name {
                            "first_value" => (a..b).find(inside).map_or(Null, |j| args(p[j])[0].clone()),
                            "last_value" => (a..b).rev().find(inside).map_or(Null, |j| args(p[j])[0].clone()),
                            "nth_value" => { let k = match apply(arg(1), Aff::Numeric) { Int(k) if k > 0 => k as usize, _ => return fail("second argument to nth_value must be a positive integer") }; (a..b).filter(inside).nth(k - 1).map_or(Null, |j| args(p[j])[0].clone()) }
                            _ => {
                                if let Some((x, y, v)) = &last { if (*x, *y) == (a, b) && w.exclude == Exclude::None { out[me as usize] = v.clone(); continue } }
                                let v = if grows { let acc = acc.as_mut().expect("an aggregate"); while done < b { if passes(p[done]) { acc.add(args(p[done]), &w.json, w.coll).or_else(fail)?; } done += 1 } acc.finish() } else if slides || sorts {
                                    if a < from || b < to || a >= b { (from, to) = (a, a); line.clear(); acc = w.agg.map(|a| Acc::new(a, false)) }
                                    let acc = acc.as_mut().expect("an aggregate");
                                    // rows that come and go between two frames were never there
                                    if a > to { for j in from..to { if slides && passes(p[j]) { acc.undo(args(p[j]).first()) } } line.clear(); (from, to) = (a, a) }
                                    while to < b { if passes(p[to]) { let x = args(p[to]); if slides { acc.add(x, &w.json, w.coll).or_else(fail)?; } else if !matches!(x[0], Null) {
                                        while let Some(k) = line.back() { let o = compare(&args(p[*k])[0], &x[0], w.coll); if if w.agg == Some(Agg::Min) { o.is_ge() } else { o.is_le() } { line.pop_back(); } else { break } }
                                        line.push_back(to);
                                    } } to += 1 }
                                    while from < a { if slides && passes(p[from]) { acc.undo(args(p[from]).first()) } from += 1 }
                                    while line.front().is_some_and(|k| *k < a) { line.pop_front(); }
                                    if slides { acc.finish() } else { Ok(line.front().map_or(Null, |k| args(p[*k])[0].clone())) }
                                } else { let mut acc = Acc::new(w.agg.expect("an aggregate"), false); for j in (a..b).filter(inside) { if passes(p[j]) { acc.add(args(p[j]), &w.json, w.coll).or_else(fail)?; } } acc.finish() }.or_else(fail)?;
                                last = Some((a, b, v.clone()));
                                v
                            }
                        }
                    }
                }
            }
        }
        Ok((out, order))
    }
}
/// The last value of a key, which is the row id.
#[inline]
fn last(b: &[u8]) -> crate::sqlite::Res<Option<i64>> {
    let Some(&h) = b.first() else { return Ok(None) };
    let h = h as usize;
    // it ends both the header and the record
    if h < 128 && h <= b.len() && h > 1 && (b[h - 1] < 128 && (h == 2 || b[h - 2] < 128)) { let t = b[h - 1] as u64; if matches!(t, 1..=6 | 8 | 9) { let k = [0, 1, 2, 3, 4, 6, 8, 0, 0, 0][t as usize]; if h + k <= b.len() { return Ok(whole_number(t, &b[b.len() - k..])) } } }
    let mut at = None;
    columns(b, |_, t, d| { at = whole_number(t, d); true })?;
    Ok(at)
}

/// Rows to be sorted, all in one list, with a number for each that sorts like its first two columns.
struct Sorter { by: Vec<(usize, bool, bool, Collation)>, /** do the numbers say anything? */ sure: bool, width: usize, cells: Vec<Cell>, at: Vec<(u64, u32)>, kept: usize }
impl Sorter {
    fn new(by: Vec<(usize, bool, bool, Collation)>) -> Sorter { Sorter { sure: by.iter().take(2).all(|o| o.1 != o.2), by, width: 0, cells: vec![], at: vec![], kept: 0 } }
    #[inline]
    fn mark(&self, r: &[Cell]) -> u64 {
        if !self.sure { return 0 }
        let part = |o: &(usize, bool, bool, Collation)| Part { collation: o.3, desc: o.1 };
        sort_mark(&r[self.by[0].0], part(&self.by[0]), self.by.get(1).map(|o| (&r[o.0], part(o))))
    }
    fn cmp(&self, a: &[Cell], b: &[Cell]) -> Ordering { for o in &self.by { let c = match (&a[o.0], &b[o.0]) { (Int(x), Int(y)) => if o.1 { y.cmp(x) } else { x.cmp(y) }, (x, y) => sort_cmp(x, y, o.1, o.2, o.3) }; if c.is_ne() { return c } } Ordering::Equal }
    #[inline]
    fn push(&mut self, m: u64, r: &[Cell]) { self.width = r.len(); self.at.push((m, self.at.len() as u32)); self.cells.extend_from_slice(r) }
    #[inline]
    fn row(&self, i: u32) -> &[Cell] { &self.cells[i as usize * self.width..][..self.width] }
    /// Does a row come after all those that `keep` left?
    fn late(&self, m: u64, r: &[Cell]) -> bool { let w = self.at[self.worst()]; m > w.0 || m == w.0 && !self.cmp(r, self.row(w.1)).is_lt() }
    fn worst(&self) -> usize { self.kept - 1 }
    fn sort(&mut self) {
        let mut at = std::mem::take(&mut self.at);
        at.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| self.cmp(self.row(a.1), self.row(b.1))).then(a.1.cmp(&b.1)));
        self.at = at;
    }
    /// Leaves only the first `n`.
    fn keep(&mut self, n: usize) {
        self.sort();
        self.at.truncate(n);
        let w = self.width;
        let mut cells = Vec::with_capacity(self.cells.len());
        for (k, x) in self.at.iter_mut().enumerate() { cells.extend_from_slice(&self.cells[x.1 as usize * w..][..w]); x.1 = k as u32 }
        self.cells = cells;
        self.kept = self.at.len();
    }
}

/// What a query takes out of each row, if it does nothing but look rows up by key: a place in the record, and whether it holds floats.
#[derive(Debug, Clone, Copy)]
pub enum Take { Id, Col(usize, bool) }
impl Level {
    /// Is this the condition that gave the row id the row was looked up by?
    pub fn found_by(&self, x: &X, alias: Option<usize>) -> bool {
        let (Access::Rowid(id), X::Cmp(Op::Eq, a, b, ..)) = (&self.access, x) else { return false };
        let is_id = |x: &X| matches!(x, X::Reg(r) if *r == self.base + self.width || alias.is_some_and(|a| *r == self.base + a));
        let same = |x: &X| match (x, id) { (X::Bind(a), X::Bind(b)) => a == b, (X::Lit(Int(a)), X::Lit(Int(b))) => a == b, _ => false };
        is_id(a) && same(b) || is_id(b) && same(a)
    }
}
impl Sel {
    pub fn takes(&self) -> Option<Box<[Take]>> {
        let Body::Core(c) = &self.body else { return None };
        let [l] = &c.levels[..] else { return None };
        let Source::Table(t) = &l.src else { return None };
        let ready = |x: &X| matches!(x, X::Bind(_) | X::Lit(_));
        let by_key = match &l.access { Access::Rowid(x) => ready(x), Access::Index { eq, lo: None, hi: None, rev: false, covers: false, .. } => eq.iter().all(|p| matches!(p, Probe::One(x, ..) if ready(x))), _ => false };
        if !by_key || t.clustered.is_some() || !self.order.is_empty() || self.limit.is_some() || self.offset.is_some() || c.values.is_some() || c.group.is_some() || !c.wins.is_empty() || c.distinct || !c.pre.is_empty() || !c.extra.is_empty() || l.left || l.right || !l.on.is_empty() || !l.tests.iter().all(|x| l.found_by(x, t.alias)) || !l.made.is_empty() || !l.quick.iter().all(|q| ready(&q.with)) { return None }
        c.out.iter().map(|x| {
            let X::Reg(r) = x else { return None };
            let c = r.checked_sub(l.base).filter(|c| *c <= l.width)?;
            if c == l.width || Some(c) == t.alias { return Some(Take::Id) }
            t.stored.iter().position(|s| *s == c).map(|p| Take::Col(p, t.cols[c].aff == Aff::Real))
        }).collect()
    }
}
/// Looks rows up by key and makes them straight from their records. `false`: this needs the long way after all.
pub fn look_up(c: &mut Conn, s: &Sel, take: &[Take], binds: &[Cell], out: &mut Vec<Row>) -> Res<bool> {
    let Body::Core(core) = &s.body else { return Ok(false) };
    let l = &core.levels[0];
    let Source::Table(t) = &l.src else { return Ok(false) };
    let get = |x: &X| match x { X::Bind(i) => binds.get(*i).cloned().unwrap_or(Null), X::Lit(c) => c.clone(), _ => Null };
    let with: Vec<Cell> = l.quick.iter().map(|q| soften(get(&q.with), q.aff)).collect();
    let most = take.iter().map(|t| if let Take::Col(p, _) = t { p + 1 } else { 0 }).chain(l.quick.iter().map(|q| q.at + 1)).max().unwrap_or(0);
    if most > 64 { return Ok(false) }
    let (mut lay, mut open, case) = ([(0, 0); 64], vec![], c.world.case);
    // a row, if it passes; or nothing if that takes more than its record
    let mut make = |id: i64, d: &[u8]| -> crate::sqlite::Res<Option<Option<Row>>> {
        let n = layout(d, &mut lay[..most])?;
        if n < most { return Ok(None) }
        if !with.is_empty() { let y = Run::passes(l, &with, case, d, &lay[..n], &mut open); if !y { return Ok(Some(None)) } if !open.is_empty() { return Ok(None) } }
        Ok(Some(Some(take.iter().map(|t| match t {
            Take::Id => Int(id),
            Take::Col(p, real) => { let d = body(d, lay[*p]); match whole_number(lay[*p].0, d) { Some(i) => if *real { Real(i as f64) } else { Int(i) }, None => value(lay[*p].0, d) } }
        }).collect())))
    };
    let file = &mut c.dbs[t.db].file;
    match &l.access {
        Access::Rowid(x) => {
            let Some(id) = (match get(x) { Int(i) => Some(i), c => as_rowid(&c) }) else { return Ok(true) };
            match file.look_up(t.root, id, |d| make(id, d))? { None | Some(Some(None)) => {} Some(None) => return Ok(false), Some(Some(Some(r))) => out.push(r) }
            Ok(true)
        }
        Access::Index { ix, eq, .. } => {
            let mut key = Vec::with_capacity(eq.len());
            for p in eq { let Probe::One(x, a, null) = p else { return Ok(false) }; let v = soften(get(x), *a); if matches!(v, Null) && !null { return Ok(true) } key.push(v) }
            let mut cur = Cursor::new();
            cur.seek_key(file, ix.root, &key, &ix.parts, false)?;
            let (mut ids, mut places): (Vec<i64>, Vec<_>) = (Vec::with_capacity(32), Vec::with_capacity(32));
            while cur.valid() {
                let Some((node, mut i, end)) = cur.stretch(&key, &ix.parts)? else { out.clear(); return Ok(false) };
                let more = end == node.len() || !node.is_leaf() && end > i;
                while i < end {
                    let to = end.min(i + 32);
                    ids.clear();
                    for k in i..to { ids.push(file.see(&node, k, last)?.unwrap_or(0)) }
                    i = to;
                    file.look_up_all(t.root, &ids, &mut places)?;
                    for (id, p) in ids.iter().zip(&places) {
                        let Some((n, k)) = p else { return Err(Fault { code: 11, message: format!("database disk image is malformed: index {} has a row that is not in the table", ix.name), how: None }.into()) };
                        match file.see(n, *k, |d| make(*id, d))? { None => { out.clear(); return Ok(false) } Some(Some(r)) => out.push(r), Some(None) => {} }
                    }
                }
                if !more { break }
                cur.skip_to(end - 1);
                cur.next(file)?;
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

impl CtePlan {
    /// The step of a recursive query, if it is only about one row at a time and says the same each time.
    fn chain(&self) -> Option<(&Core_, &Level)> {
        let [(Compound::UnionAll, c)] = &self.step[..] else { return None };
        let [l] = &c.levels[..] else { return None };
        let plain = matches!(l.src, Source::Cte(id) if id == self.id) && matches!(l.access, Access::Scan(_)) && !l.left && !l.right && c.values.is_none() && c.group.is_none() && c.wins.is_empty() && !c.distinct && self.order.is_empty() && self.limit.is_none() && self.offset.is_none();
        (plain && !c.out.iter().chain(&c.pre).chain(&l.tests).chain(&l.on).any(shaky)).then_some((c, l))
    }
}

/// Is a query about rows with certain keys, and nothing is read whole?
pub fn few(c: &Core_) -> bool { c.values.is_none() && !c.levels.is_empty() && c.levels.iter().all(|l| match &l.access { Access::Rowid(_) => true, Access::Index { eq, .. } => !eq.is_empty(), _ => false }) }
impl Sel { pub fn short(&self) -> bool { matches!(&self.body, Body::Core(c) if few(c)) } }

/// An integer written out, without an allocation.
fn digits<'b>(c: &Cell, b: &'b mut [u8; 20]) -> Option<&'b [u8]> {
    let Int(i) = c else { return None };
    let (mut n, mut k) = (i.unsigned_abs(), 20);
    loop { k -= 1; b[k] = b'0' + (n % 10) as u8; n /= 10; if n == 0 { break } }
    if *i < 0 { k -= 1; b[k] = b'-' }
    Some(&b[k..])
}
pub fn binary(op: Op, a: &Cell, b: &Cell) -> Cell {
    if matches!(a, Null) || matches!(b, Null) { return Null }
    match op {
        Op::Concat => { let (mut p, mut q) = ([0; 20], [0; 20]); let (x, y) = (digits(a, &mut p), digits(b, &mut q)); let (x, y) = (match x { Some(x) => x.into(), None => bytes(a) }, match y { Some(y) => y.into(), None => bytes(b) }); if x.len() + y.len() <= 64 { let mut v = [0; 64]; v[..x.len()].copy_from_slice(&x); v[x.len()..x.len() + y.len()].copy_from_slice(&y); return Text(v[..x.len() + y.len()].into()) } let mut v = Vec::with_capacity(x.len() + y.len()); v.extend_from_slice(&x); v.extend_from_slice(&y); Text(v.into()) }
        Op::BitAnd | Op::BitOr | Op::Shl | Op::Shr => {
            let (x, mut n) = (to_int(a), to_int(b));
            Int(match op { Op::BitAnd => x & n, Op::BitOr => x | n, _ => { let mut left = op == Op::Shl; if n < 0 { left = !left; n = n.saturating_neg() } if n >= 64 { if left || x >= 0 { 0 } else { -1 } } else if left { ((x as u64) << n) as i64 } else { x >> n } } })
        }
        Op::Rem => { let (x, y) = (to_int(a), to_int(b)); let (a, b) = (to_num(a), to_num(b)); if y == 0 { return Null } let r = x.wrapping_rem(y); if matches!((&a, &b), (Int(_), Int(_))) { Int(r) } else { Real(r as f64) } }
        _ => {
            let (a, b) = (to_num(a), to_num(b));
            if let (Int(x), Int(y)) = (&a, &b) {
                let r = match op { Op::Add => x.checked_add(*y), Op::Sub => x.checked_sub(*y), Op::Mul => x.checked_mul(*y), _ => { if *y == 0 { return Null } x.checked_div(*y) } };
                if let Some(r) = r { return Int(r) }
            }
            let (x, y) = (to_real(&a), to_real(&b));
            let r = match op { Op::Add => x + y, Op::Sub => x - y, Op::Mul => x * y, _ => { if y == 0.0 { return Null } x / y } };
            if r.is_nan() { Null } else { Real(r) }
        }
    }
}
