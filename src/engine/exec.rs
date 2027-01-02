//! Runs plans. Everything is materialized; joins hash when they can.
use super::ast::{Exclude, JoinKind, Op, SetOp, Unit};
use super::bind::*;
use super::func::{self, Acc};
use super::value::*;
use super::table::Keyed;
use super::tree::ahead;
use super::{Db, Index, Table};
use std::cell::RefCell;
use std::cmp::Ordering;
use std::hash::BuildHasherDefault;
pub type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasherDefault<Fast>>;
type HashSet<K> = std::collections::HashSet<K, BuildHasherDefault<Fast>>;
use std::rc::Rc;

pub type Row = Rc<[Value]>;

/// Fills a new row in place.
pub fn make_row(n: usize, mut f: impl FnMut(usize) -> Res<Value>) -> Res<Row> {
    let mut r: Row = (0..n).map(|_| Value::Null).collect();
    for (i, v) in Rc::get_mut(&mut r).expect("just made").iter_mut().enumerate() { *v = f(i)? }
    Ok(r)
}

/// The current row, its aggregates and window results, and the enclosing query's.
#[derive(Clone, Copy)]
pub struct Env<'a> { pub up: Option<&'a Env<'a>>, pub row: &'a [Value], pub agg: &'a [Value], pub win: &'a [Value] }
impl<'a> Env<'a> {
    pub fn root() -> Env<'static> { Env { up: None, row: &[], agg: &[], win: &[] } }
    pub fn of(row: &'a [Value], up: Option<&'a Env<'a>>) -> Env<'a> { Env { up, row, agg: &[], win: &[] } }
}

/// A short multiply-and-rotate hash: join and grouping keys need speed, not resistance to attack.
#[derive(Default)]
pub struct Fast(u64);
impl std::hash::Hasher for Fast {
    fn finish(&self) -> u64 { self.0.rotate_left(26) }
    fn write(&mut self, b: &[u8]) {
        for c in b.chunks(8) { let mut w = [0; 8]; w[..c.len()].copy_from_slice(c); self.write_u64(u64::from_le_bytes(w)) }
        self.write_u64(b.len() as u64);
    }
    fn write_u8(&mut self, i: u8) { self.write_u64(i as u64) }
    fn write_u32(&mut self, i: u32) { self.write_u64(i as u64) }
    fn write_i32(&mut self, i: i32) { self.write_u64(i as u64) }
    fn write_usize(&mut self, i: usize) { self.write_u64(i as u64) }
    fn write_i128(&mut self, i: i128) { self.write_u64(i as u64); self.write_u64((i >> 64) as u64) }
    fn write_u64(&mut self, i: u64) { self.0 = (self.0 ^ i).wrapping_mul(0xF135_7AEA_2E62_A9C5).rotate_left(23) }
}

struct Cached { rows: Vec<Row>, set: Option<HashSet<Key>>, nulls: bool }
pub struct Ctx<'a> { pub db: &'a Db, ctes: RefCell<HashMap<usize, Rc<Vec<Row>>>>, cache: RefCell<HashMap<usize, Rc<Cached>>>, /** compiled LIKE patterns, by parameter or else by text */ likes: RefCell<Vec<(Option<usize>, String, func::Pattern)>>,
    /// the join planner's samples: how selective some tests are, how many values a column has
    pub(super) guesses: RefCell<HashMap<(usize, usize), f64>>,
    /// the time of the statement, read when first asked for
    now: std::cell::Cell<Option<i64>>,
    pub params: &'a [Value] }

pub const MAX_ROWS: usize = 50_000_000;

/// Runs of rows handed on one at a time.
pub(super) type Sink<'s> = &'s mut dyn FnMut(&Row) -> Res<()>;

fn test(v: Value) -> bool { v.truth() == Some(true) }
fn bool3(b: Option<bool>) -> Value { b.map_or(Value::Null, Value::Bool) }
fn holds(op: Op, o: Ordering) -> bool { match op { Op::Eq => o.is_eq(), Op::Ne => o.is_ne(), Op::Lt => o.is_lt(), Op::Le => o.is_le(), Op::Gt => o.is_gt(), _ => o.is_ge() } }

pub fn sort_cmp(a: &[Value], b: &[Value], how: &[(bool, bool)]) -> Ordering {
    for ((x, y), (desc, nf)) in a.iter().zip(b).zip(how) {
        let o = match (x.is_null(), y.is_null()) {
            (true, true) => Ordering::Equal,
            (true, false) => if *nf { Ordering::Less } else { Ordering::Greater },
            (false, true) => if *nf { Ordering::Greater } else { Ordering::Less },
            _ => { let o = x.cmp(y); if *desc { o.reverse() } else { o } }
        };
        if o.is_ne() { return o }
    }
    Ordering::Equal
}

#[inline(always)]
fn peek<'x>(b: &'x B, env: &Env<'x>, params: &'x [Value]) -> Option<&'x Value> {
    match &b.k { BK::Ref(0, Src::Row, i) => Some(&env.row[*i]), BK::Const(v) => Some(v), BK::Param(i, _) => Some(&params[*i]), BK::Cast(..) => below(b, env, params), _ => None }
}
fn below<'x>(b: &'x B, env: &Env<'x>, params: &'x [Value]) -> Option<&'x Value> {
    match &b.k {
        // these casts leave the value as it is
        BK::Cast(x, _) if matches!((x.ty, b.ty), (Type::Varchar(_), Type::Text) | (Type::SmallInt, Type::Int | Type::BigInt) | (Type::Int, Type::BigInt)) => peek(x, env, params),
        _ => None,
    }
}

/// The column behind an expression whose value orders exactly like the column's.
pub fn column(b: &B) -> Option<usize> {
    match &b.k {
        BK::Ref(0, Src::Row, i) => Some(*i),
        BK::Cast(x, _) => {
            let whole = |t| matches!(t, Type::SmallInt | Type::Int | Type::BigInt);
            let widens = match (x.ty, b.ty) {
                (Type::SmallInt, Type::Int | Type::BigInt) | (Type::Int, Type::BigInt) | (Type::Varchar(_), Type::Text) | (Type::Numeric(_), Type::Numeric(None)) => true,
                (f, Type::Numeric(None)) => whole(f),
                _ => false,
            };
            if widens { column(x) } else { None }
        }
        _ => None,
    }
}
/// Does it keep one value for the whole scan?
fn fixed(b: &B) -> bool { let mut ok = true; walk(b, &mut |x| match &x.k { BK::Ref(0, ..) => ok = false, BK::Sub(s) => ok &= s.cached && s.lhs.is_empty(), _ => {} }); ok }

/// A bound on the column after an index's equal columns, and whether the value itself is allowed.
type Edge = Option<(Value, bool)>;
/// Part of an index: the positions of the matching entries.
pub struct Path<'t> { index: &'t Index, spans: Vec<(usize, usize)> }
impl Path<'_> { pub fn count(&self) -> usize { self.spans.iter().map(|s| s.1 - s.0).sum() } }

/// An index that can be searched with a join's keys: for each leading column, which key to use.
pub struct Probe<'t, 'p> { index: &'t Index, pub keys: Vec<usize>, ids: bool, tests: &'p [B] }

impl<'a> Ctx<'a> {
    pub fn new(db: &'a Db, params: &'a [Value]) -> Self { Ctx { db, params, now: Default::default(), ctes: Default::default(), cache: Default::default(), likes: Default::default(), guesses: Default::default() } }

    fn now(&self) -> i64 {
        if self.now.get().is_none() { self.now.set(Some(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_micros() as i64))) }
        self.now.get().unwrap()
    }

    // ---- expressions ----

    /// Is the condition true? The same as evaluating it, without making a value of the answer.
    pub(super) fn holds(&self, b: &B, env: &Env) -> Res<bool> {
        match &b.k {
            BK::Cmp(op, x, y) => if let (Some(x), Some(y)) = (peek(x, env, self.params), peek(y, env, self.params)) {
                return Ok(!x.is_null() && !y.is_null() && holds(*op, x.cmp(y)))
            } else if x.ty.is_whole() && y.ty.is_whole() {
                let (x, y) = (self.whole(x, env)?, self.whole(y, env)?);
                return Ok(x.zip(y).is_some_and(|(x, y)| holds(*op, x.cmp(&y))));
            },
            BK::IsNull(x) => if let Some(v) = peek(x, env, self.params) { return Ok(v.is_null()) },
            _ => {}
        }
        self.eval(b, env).map(test)
    }

    pub fn eval(&self, b: &B, env: &Env) -> Res<Value> {
        use Value::*;
        Ok(match &b.k {
            BK::Const(v) => v.clone(),
            BK::Param(i, _) => self.params[*i].clone(),
            BK::Ref(d, src, i) => {
                let mut e = env;
                for _ in 0..*d { e = e.up.expect("outer row") }
                match src { Src::Row => e.row[*i].clone(), Src::Agg => e.agg[*i].clone(), Src::Win => e.win[*i].clone() }
            }
            BK::And(x, y) => match self.eval(x, env)?.truth() {
                Some(false) => Bool(false),
                x => match self.eval(y, env)?.truth() { Some(false) => Bool(false), y => bool3(x.and(y)) },
            },
            BK::Or(x, y) => match self.eval(x, env)?.truth() {
                Some(true) => Bool(true),
                x => match self.eval(y, env)?.truth() { Some(true) => Bool(true), y => bool3(x.and(y)) },
            },
            BK::Not(x) => bool3(self.eval(x, env)?.truth().map(|b| !b)),
            BK::Neg(x) => match self.eval(x, env)? { Null => Null, Int(i) => check_int(i.checked_neg(), b.ty)?, Dbl(f) => Dbl(-f), Iv(i) => Value::iv(i.neg()), v => match v.as_num() { Some(d) => Value::num(Dec { m: -d.m, s: d.s }), None => v } },
            BK::Cmp(op, x, y) => {
                // plain columns and constants need no copy
                if let (Some(x), Some(y)) = (peek(x, env, self.params), peek(y, env, self.params)) { return Ok(if x.is_null() || y.is_null() { Null } else { Bool(holds(*op, x.cmp(y))) }) }
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                if x.is_null() || y.is_null() { Null } else { Bool(holds(*op, x.cmp(&y))) }
            }
            BK::Arith(..) if b.ty.is_whole() => self.whole(b, env)?.map_or(Null, Int),
            BK::Arith(op, x, y) => { let (x, y) = (self.eval(x, env)?, self.eval(y, env)?); if x.is_null() || y.is_null() { Null } else { arith(*op, x, y, b.ty)? } }
            BK::IsNull(x) => Bool(match peek(x, env, self.params) { Some(v) => v.is_null(), None => self.eval(x, env)?.is_null() }),
            BK::IsTruth(x, t) => Bool(self.eval(x, env)?.truth() == *t),
            BK::Distinct(x, y) => { let (x, y) = (self.eval(x, env)?, self.eval(y, env)?); Bool(Key(vec![x]) != Key(vec![y])) }
            BK::In(x, l) => {
                let x = self.eval(x, env)?;
                if x.is_null() { return Ok(Null) }
                let mut null = false;
                for y in l { let y = self.eval(y, env)?; if y.is_null() { null = true } else if x.cmp(&y).is_eq() { return Ok(Bool(true)) } }
                if null { Null } else { Bool(false) }
            }
            BK::Case(w, e) => {
                for (c, v) in w { if test(self.eval(c, env)?) { return self.eval(v, env) } }
                match e { Some(e) => self.eval(e, env)?, None => Null }
            }
            BK::Cast(x, how) => cast(self.eval(x, env)?, x.ty, b.ty, *how)?,
            BK::Func("LIKE", a) if a.len() == 2 && matches!(&a[1].k, BK::Const(_) | BK::Param(..)) => {
                let p = peek(&a[1], env, self.params).unwrap();
                let own;
                let (Some(p), Some(x)) = (p.as_str(), (match peek(&a[0], env, self.params) { Some(v) => v, None => { own = self.eval(&a[0], env)?; &own } }).as_str()) else { return Ok(Null) };
                let slot = if let BK::Param(i, _) = a[1].k { Some(i) } else { None };
                if let Some(l) = self.likes.borrow().iter().find(|l| l.0 == slot && (slot.is_some() || l.1 == p)) { return Ok(Bool(l.2.matches(x))) }
                let l = func::Pattern::new(p, None)?;
                let r = l.matches(x);
                self.likes.borrow_mut().push((slot, p.to_string(), l));
                Bool(r)
            }
            BK::Func(n, a) => { let v = a.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?; func::call(n, &v, |i| a[i].ty, &|| self.now())? }
            BK::Extreme(max, a) => {
                // SQL:2023: any NULL argument makes the result NULL
                let v = a.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?;
                if v.iter().any(Value::is_null) { Null } else { v.into_iter().reduce(|a, b| if b.cmp(&a) == if *max { Ordering::Greater } else { Ordering::Less } { b } else { a }).unwrap() }
            }
            BK::Sub(s) => self.sub(s, env)?,
        })
    }
    /// An integer expression, without going through a `Value` at every step.
    pub(super) fn whole(&self, b: &B, env: &Env) -> Res<Option<i64>> {
        if let Some(Value::Int(i)) = peek(b, env, self.params) { return Ok(Some(*i)) }
        if let BK::Arith(op, x, y) = &b.k {
            if x.ty.is_whole() && y.ty.is_whole() {
                let (x, y) = (self.whole(x, env)?, self.whole(y, env)?);
                let (Some(x), Some(y)) = (x, y) else { return Ok(None) };
                return whole(*op, x, y, b.ty).map(Some);
            }
            let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
            if x.is_null() || y.is_null() { return Ok(None) }
            return arith(*op, x, y, b.ty).map(|v| Some(v.int()));
        }
        Ok(match self.eval(b, env)? { Value::Null => None, v => Some(v.int()) })
    }
    fn sub(&self, s: &Sub, env: &Env) -> Res<Value> {
        let lhs = s.lhs.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?;
        let hit = s.cached.then(|| self.cache.borrow().get(&s.id).cloned()).flatten();
        let r = match hit {
            Some(r) => r,
            None => {
                let rows = self.run(&s.plan, env)?;
                let set = (s.cached && matches!(s.kind, SubKind::Quant(Op::Eq, false) | SubKind::Quant(Op::Ne, true))).then(|| rows.iter().filter(|r| !r.iter().any(Value::is_null)).map(|r| Key(r.to_vec())).collect::<HashSet<_>>());
                let r = Rc::new(Cached { nulls: rows.iter().any(|r| r.iter().any(Value::is_null)), rows, set });
                if s.cached { self.cache.borrow_mut().insert(s.id, r.clone()); }
                r
            }
        };
        Ok(match s.kind {
            SubKind::Exists => Value::Bool(!r.rows.is_empty()),
            SubKind::Scalar => match &r.rows[..] { [] => Value::Null, [x] => x[0].clone(), _ => return err("21000", "subquery used as an expression returned more than one row") },
            SubKind::Quant(op, all) => {
                if r.rows.is_empty() { return Ok(Value::Bool(all)) }
                if let (Some(set), false, false) = (&r.set, lhs.iter().any(Value::is_null), r.nulls) { return Ok(Value::Bool(set.contains(&Key(lhs)) != all)) }
                let mut unknown = false;
                for row in &r.rows {
                    // = over rows: false beats unknown beats true
                    let mut t = Some(true);
                    for (a, b) in lhs.iter().zip(row.iter()) {
                        if a.is_null() || b.is_null() { if t == Some(true) { t = None } } else if !holds(if lhs.len() > 1 { Op::Eq } else { op }, a.cmp(b)) { t = Some(false) }
                    }
                    if lhs.len() > 1 && op == Op::Ne { t = t.map(|b| !b) }
                    match t { None => unknown = true, Some(b) if b != all => return Ok(Value::Bool(b)), _ => {} }
                }
                if unknown { Value::Null } else { Value::Bool(all) }
            }
        })
    }

    // ---- queries ----

    pub fn ctes(&self, v: &[CtePlan], env: &Env) -> Res<()> {
        for c in v {
            let mut rows = self.run(&c.plan, env)?;
            if let Some((step, all)) = &c.step {
                if let Some(s) = self.plain_step(step, c.id) { self.ctes.borrow_mut().insert(c.id, Rc::new(self.grow(s, *all, rows, env)?)); continue }
                let mut seen: HashSet<Key> = HashSet::default();
                if !all { rows.retain(|r| seen.insert(Key(r.to_vec()))) }
                let mut work = rows.clone();
                while !work.is_empty() {
                    self.ctes.borrow_mut().insert(c.id, Rc::new(work));
                    work = self.run(step, env)?;
                    if !all { work.retain(|r| seen.insert(Key(r.to_vec()))) }
                    rows.extend(work.iter().cloned());
                    if rows.len() > MAX_ROWS { return err("54000", format!("recursive query passed {MAX_ROWS} rows")) }
                }
            }
            self.ctes.borrow_mut().insert(c.id, Rc::new(rows));
        }
        Ok(())
    }

    /// A recursive step that makes at most one new row from each row, looking at nothing else?
    fn plain_step<'p>(&self, p: &'p Plan, id: usize) -> Option<&'p SelectPlan> {
        let Node::Select(s) = &p.body else { return None };
        let lone = matches!(s.from, FromPlan::Cte(i) if i == id) && p.ctes.is_empty() && p.sort.is_empty() && p.distinct_on.is_empty() && p.limit.is_none() && p.offset.is_none() && s.group.is_none() && s.having.is_none() && s.wins.is_empty() && !s.distinct && s.proj.len() == p.cols.len();
        (lone && s.proj.iter().chain(&s.filter).all(|b| walk(b, &mut |_| {}))).then_some(s)
    }
    /// Runs such a step until nothing new comes: each row in turn adds its successor at the end.
    fn grow(&self, s: &SelectPlan, all: bool, mut rows: Vec<Row>, env: &Env) -> Res<Vec<Row>> {
        let mut seen: HashSet<Key> = HashSet::default();
        if !all { rows.retain(|r| seen.insert(Key(r.to_vec()))) }
        let mut i = 0;
        while i < rows.len() {
            let e = Env::of(&rows[i], Some(env));
            i += 1;
            if let Some(f) = &s.filter { if !self.holds(f, &e)? { continue } }
            let r = make_row(s.proj.len(), |k| self.eval(&s.proj[k], &e))?;
            if all || seen.insert(Key(r.to_vec())) { rows.push(r) }
            if rows.len() > MAX_ROWS { return err("54000", format!("recursive query passed {MAX_ROWS} rows")) }
        }
        Ok(rows)
    }

    pub fn run(&self, p: &Plan, env: &Env) -> Res<Vec<Row>> {
        self.ctes(&p.ctes, env)?;
        if let Some(rows) = self.first(p, env)? { return Ok(rows) }
        let mut rows = match &p.body {
            Node::Values(v) => v.iter().map(|r| r.iter().map(|b| self.eval(b, env)).collect::<Res<Row>>()).collect::<Res<_>>()?,
            Node::Nested(q) => self.run(q, env)?,
            Node::Rows(f) => self.from(f, env)?,
            Node::Set(op, all, l, r) => set_op(*op, *all, self.run(l, env)?, self.run(r, env)?),
            Node::Select(s) => self.select(s, env)?,
        };
        let how: Vec<(bool, bool)> = p.sort.iter().map(|k| (k.1, k.2)).collect();
        let mut keys: Vec<Vec<Value>> = vec![];
        if !p.sort.is_empty() {
            let mut v = rows.into_iter().map(|r| { let e = Env::of(&r, Some(env)); Ok((p.sort.iter().map(|k| self.eval(&k.0, &e)).collect::<Res<Vec<_>>>()?, r)) }).collect::<Res<Vec<_>>>()?;
            v.sort_by(|a, b| sort_cmp(&a.0, &b.0, &how));
            (keys, rows) = v.into_iter().unzip();
        }
        if !p.distinct_on.is_empty() {
            let mut seen = HashSet::default();
            let mut keep = vec![];
            for r in &rows { let e = Env::of(r, Some(env)); keep.push(seen.insert(Key(p.distinct_on.iter().map(|k| self.eval(k, &e)).collect::<Res<_>>()?))) }
            let mut it = keep.iter();
            rows.retain(|_| *it.next().unwrap());
            let mut it = keep.iter();
            keys.retain(|_| *it.next().unwrap());
        }
        let skip = self.count(&p.offset, "OFFSET", env)?.unwrap_or(0).min(rows.len());
        let mut end = self.count(&p.limit, "LIMIT", env)?.map_or(rows.len(), |n| n.saturating_add(skip).min(rows.len()));
        if p.ties && end > skip { while end < rows.len() && sort_cmp(&keys[end], &keys[end - 1], &how).is_eq() { end += 1 } }
        rows.truncate(end);
        rows.drain(..skip.min(rows.len()));
        let w = p.cols.len();
        if rows.first().is_some_and(|r| r.len() > w) { rows = rows.into_iter().map(|r| r[..w].into()).collect() }
        Ok(rows)
    }

    fn count(&self, b: &Option<B>, what: &str, env: &Env) -> Res<Option<usize>> {
        Ok(match b.as_ref().map(|b| self.eval(b, env)).transpose()? { None | Some(Value::Null) => None, Some(v) if v.int() < 0 => return err("2201W", format!("{what} must not be negative")), Some(v) => Some(v.int() as usize) })
    }
    /// ORDER BY with LIMIT over a plain SELECT: keeps only the rows that can still be returned.
    /// `None` if the query is not of that kind.
    fn first(&self, p: &Plan, env: &Env) -> Res<Option<Vec<Row>>> {
        let Node::Select(s) = &p.body else { return Ok(None) };
        if p.sort.is_empty() || p.limit.is_none() || p.ties || !p.distinct_on.is_empty() || s.group.is_some() || s.having.is_some() || s.distinct || !s.wins.is_empty() { return Ok(None) }
        let Some(by) = p.sort.iter().map(|k| match k.0.k { BK::Ref(0, Src::Row, i) => Some((i, &s.proj[i])), _ => None }).collect::<Option<Vec<_>>>() else { return Ok(None) };
        // an output that could fail must be computed for every row, as without a limit
        let plain = |b: &B| match &b.k { BK::Const(_) | BK::Param(..) | BK::Ref(..) => true, BK::Cast(x, _) => column(x).is_some() && column(b).is_some(), _ => false };
        if !s.proj.iter().enumerate().all(|(i, b)| plain(b) || by.iter().any(|k| k.0 == i)) { return Ok(None) }
        let (Ok(Some(n)), Ok(skip)) = (self.count(&p.limit, "LIMIT", env), self.count(&p.offset, "OFFSET", env)) else { return Ok(None) };
        let n = n.saturating_add(skip.unwrap_or(0));
        if n == 0 { return Ok(None) }
        let by: Vec<&B> = by.into_iter().map(|k| k.1).collect();
        let rows = match self.in_order(s, p, &by, n, env)? {
            Some(r) => r,
            None => {
                let how: Vec<(bool, bool)> = p.sort.iter().map(|k| (k.1, k.2)).collect();
                // the best rows so far, with their arrival order; cut back to `n` whenever it doubles
                let mut top: Vec<(Vec<Value>, usize, Row)> = vec![];
                let cmp = |a: &(Vec<Value>, usize, Row), b: &(Vec<Value>, usize, Row)| sort_cmp(&a.0, &b.0, &how).then(a.1.cmp(&b.1));
                let mut worst: Option<Vec<Value>> = None;
                let mut seq = 0;
                self.each(&s.from, s.filter.as_ref(), &s.proj.iter().collect::<Vec<_>>(), env, &mut |r| {
                    seq += 1;
                    let e = Env::of(r, Some(env));
                    if let Some(w) = &worst {
                        for ((b, w), h) in by.iter().zip(w).zip(&how) {
                            let own;
                            let v = match peek(b, &e, self.params) { Some(v) => v, None => { own = self.eval(b, &e)?; &own } };
                            match sort_cmp(std::slice::from_ref(v), std::slice::from_ref(w), &[*h]) { Ordering::Less => break, Ordering::Greater => return self.rest(&by, &e), _ => {} }
                        }
                    }
                    top.push((by.iter().map(|b| self.eval(b, &e)).collect::<Res<_>>()?, seq, r.clone()));
                    if top.len() >= n.saturating_mul(2).max(64) {
                        top.select_nth_unstable_by(n - 1, cmp);
                        top.truncate(n);
                        worst = Some(top[n - 1].0.clone());
                    }
                    Ok(())
                })?;
                top.sort_unstable_by(cmp);
                top.truncate(n);
                top.into_iter().map(|t| t.2).collect()
            }
        };
        let w = p.cols.len();
        rows.iter().skip(skip.unwrap_or(0)).map(|r| { let e = Env::of(r, Some(env)); s.proj[..w].iter().map(|b| self.eval(b, &e)).collect() }).collect::<Res<_>>().map(Some)
    }
    /// Computes sort keys only for the errors they may raise.
    fn rest(&self, by: &[&B], e: &Env) -> Res<()> { for b in by { if peek(b, e, self.params).is_none() { self.eval(b, e)?; } } Ok(()) }
    /// The first `n` rows from an index that already has the order, if that looks quick.
    fn in_order(&self, s: &SelectPlan, p: &Plan, by: &[&B], n: usize, env: &Env) -> Res<Option<Vec<Row>>> {
        let (FromPlan::Scan { table, ids: false, tests }, None) = (&s.from, &s.filter) else { return Ok(None) };
        let t: &Table = &self.db.tables[table];
        let desc = p.sort[0].1;
        // an index has NULLs last, so read backwards it has them first
        let cols: Vec<usize> = by.iter().zip(&p.sort).map_while(|(b, k)| column(b).filter(|c| k.1 == desc && (k.2 == desc || t.cols[*c].not_null))).collect();
        let Some(ix) = t.uniques.iter().chain(&t.indexes).find(|ix| {
            (cols.len() == by.len() && ix.cols.starts_with(&cols))
                // after a whole unique key there are no ties left to order
                || (!ix.cols.is_empty() && cols.starts_with(&ix.cols) && t.uniques.iter().any(|u| std::ptr::eq(u, *ix)) && ix.cols.iter().all(|c| t.cols[*c].not_null))
        }) else { return Ok(None) };
        if self.path(t, tests, env).is_some() { return Ok(None) }
        let len = ix.tree.len();
        let most = if tests.is_empty() { len } else { len / 4 };
        let (mut out, mut done) = (vec![], 0);
        while out.len() < n && done < len {
            if done >= most { return Ok(None) }
            let k = (n - out.len()).clamp(16, 1024).min(len - done);
            let part = if desc { ix.tree.range(len - done - k, len - done) } else { ix.tree.range(done, done + k) };
            let mut part: Vec<&Row> = part.map(|x| &x.0).collect();
            if desc { part.reverse() }
            for r in part { if out.len() < n && self.passes(tests, r, env)? { out.push(r.clone()) } }
            done += k;
        }
        Ok(Some(out))
    }
    pub(super) fn passes(&self, tests: &[B], r: &Row, env: &Env) -> Res<bool> { let e = Env::of(r, Some(env)); for b in tests { if !self.holds(b, &e)? { return Ok(false) } } Ok(true) }
    /// Hands over the rows of a FROM and WHERE one at a time, without copying them when they come
    /// from a table. `used` lists the expressions that will look at the rows, so that a join can
    /// leave out the other columns.
    pub(super) fn each(&self, f: &FromPlan, filter: Option<&B>, used: &[&B], env: &Env, g: Sink) -> Res<()> {
        let mut g = |r: &Row| if filter.map_or(Ok(true), |f| self.holds(f, &Env::of(r, Some(env))))? { g(r) } else { Ok(()) };
        match f {
            FromPlan::Scan { table, ids: false, tests } => return self.scan_each(&self.db.tables[table], tests, env, |r, _| g(r)),
            FromPlan::Cte(id) => { let rows = self.ctes.borrow()[id].clone(); return rows.iter().try_for_each(g) }
            FromPlan::Join { kind: JoinKind::Inner, lateral: false, lw, rw, .. } => {
                let (mut need, mut known) = (vec![false; lw + rw], true);
                for b in used.iter().copied().chain(filter) { known &= walk(b, &mut |x| if let BK::Ref(0, Src::Row, i) = x.k { need[i] = true }) }
                if let Some(rows) = self.inner(f, env, Some((known.then_some(&need[..]), &mut g)))? { return rows.iter().try_for_each(g) }
            }
            _ => {}
        }
        self.from(f, env)?.iter().try_for_each(g)
    }
    /// MIN and MAX of indexed columns and COUNT(*), over a whole table.
    fn from_index(&self, s: &SelectPlan, g: &GroupPlan, env: &Env) -> Res<Option<Vec<Value>>> {
        let (FromPlan::Scan { table, tests, .. }, None, true) = (&s.from, &s.filter, g.keys.is_empty() && g.sets.len() == 1) else { return Ok(None) };
        if !tests.is_empty() { return Ok(None) }
        let t: &Table = &self.db.tables[table];
        let mut out = vec![];
        for p in &g.aggs {
            if p.filter.is_some() { return Ok(None) }
            out.push(match (p.name, &p.args[..]) {
                ("COUNT", []) => Value::Int(t.rows.len() as i64),
                ("MIN" | "MAX", [x]) => {
                    let Some((ix, c)) = column(x).and_then(|c| Some((t.uniques.iter().chain(&t.indexes).find(|i| i.cols.first() == Some(&c))?, c))) else { return Ok(None) };
                    let n = ix.known();
                    let Some(e) = (if n == 0 { None } else { ix.tree.range(if p.name == "MIN" { 0 } else { n - 1 }, n).next() }) else { out.push(Value::Null); continue };
                    // of equal values (1.0 and 1.00) take the same one a scan would
                    let (a, b) = ix.span(&[e.0[c].clone()], &None, &None);
                    let e = ix.tree.range(a, b).min_by_key(|x| x.1).unwrap();
                    self.eval(x, &Env::of(&e.0, Some(env)))?
                }
                _ => return Ok(None),
            });
        }
        Ok(Some(out))
    }
    /// Grouping by one set of keys, without keeping the rows.
    fn stream(&self, s: &SelectPlan, g: &GroupPlan, env: &Env) -> Res<(Vec<Row>, Vec<Row>)> {
        if let Some(a) = self.from_index(s, g, env)? { return Ok((vec![Rc::from([])], vec![a.into()])) }
        let mut index: HashMap<Key, usize> = HashMap::default();
        // groups of a single whole-number key: by position if small, and otherwise hashed
        let (mut near, mut far): (Vec<u32>, HashMap<i64, usize>) = (vec![], HashMap::default());
        let (mut keys, mut accs): (Vec<Row>, Vec<Acc>) = (vec![], vec![]);
        let fresh = |accs: &mut Vec<Acc>| accs.extend(g.aggs.iter().map(|p| Acc::new(p.name, p.distinct, p.ty)));
        // no keys: one group, even over no rows
        if g.keys.is_empty() { keys.push(Rc::from([])); fresh(&mut accs) }
        let mut k = Key(vec![]);
        let used: Vec<&B> = g.keys.iter().chain(g.aggs.iter().flat_map(|p| p.args.iter().chain(&p.filter))).collect();
        let lone = match &g.keys[..] { [k] if k.ty.is_whole() => Some(k), _ => None };
        self.each(&s.from, s.filter.as_ref(), &used, env, &mut |r| {
            let e = Env::of(r, Some(env));
            let mut n = 0;
            let lone = match lone { Some(k) => self.whole(k, &e)?, None => None };
            if let Some(i) = lone {
                let found = if (0..1 << 16).contains(&i) {
                    if near.len() <= i as usize { near.resize((i as usize + 1).next_power_of_two(), u32::MAX) }
                    near[i as usize]
                } else { far.get(&i).map_or(u32::MAX, |n| *n as u32) };
                n = found as usize;
                if found == u32::MAX {
                    n = keys.len();
                    keys.push(Rc::from([Value::Int(i)]));
                    fresh(&mut accs);
                    if (0..1 << 16).contains(&i) { near[i as usize] = n as u32 } else { far.insert(i, n); }
                }
            } else if !g.keys.is_empty() {
                k.0.clear();
                for b in &g.keys { k.0.push(self.eval(b, &e)?) }
                n = match index.get(&k) { Some(n) => *n, None => { let n = keys.len(); keys.push(k.0[..].into()); index.insert(Key(k.0.clone()), n); fresh(&mut accs); n } };
            }
            for (p, acc) in g.aggs.iter().zip(&mut accs[n * g.aggs.len()..]) {
                if p.name == "GROUPING" { continue }
                if let Some(f) = &p.filter { if !self.holds(f, &e)? { continue } }
                match &p.args[..] {
                    [] => acc.add(&[])?,
                    [x] => match peek(x, &e, self.params) { Some(v) => acc.one(v)?, None => acc.one(&self.eval(x, &e)?)? },
                    a => acc.add(&a.iter().map(|x| self.eval(x, &e)).collect::<Res<Vec<_>>>()?)?,
                }
            }
            Ok(())
        })?;
        let n = g.aggs.len();
        let out = (0..keys.len()).map(|i| g.aggs.iter().zip(&accs[i * n..]).map(|(p, a)| if p.name == "GROUPING" { Ok(Value::Int(0)) } else { a.finish() }).collect()).collect::<Res<_>>()?;
        Ok((keys, out))
    }

    fn select(&self, s: &SelectPlan, env: &Env) -> Res<Vec<Row>> {
        if s.group.is_none() && s.having.is_none() && s.wins.is_empty() {
            let (mut out, mut seen) = (vec![], HashSet::default());
            self.each(&s.from, s.filter.as_ref(), &s.proj.iter().collect::<Vec<_>>(), env, &mut |r| {
                let e = Env::of(r, Some(env));
                let row = make_row(s.proj.len(), |i| self.eval(&s.proj[i], &e))?;
                if !s.distinct || seen.insert(Key(row.to_vec())) { out.push(row) }
                Ok(())
            })?;
            return Ok(out);
        }
        let (rows, aggs) = match &s.group {
            Some(g) if g.sets.len() == 1 && (0..g.keys.len()).all(|k| g.sets[0].contains(&k)) && g.aggs.iter().all(|p| p.order.is_empty()) => self.stream(s, g, env)?,
            g => {
                let mut rows = self.from(&s.from, env)?;
                if let Some(f) = &s.filter { rows = self.keep(rows, f, env)? }
                match g { Some(g) => self.group(g, rows, env)?, None => (rows, vec![]) }
            }
        };
        let none: Row = Rc::from([]);
        let agg = |i: usize| -> Row { aggs.get(i).cloned().unwrap_or_else(|| none.clone()) };
        let mut base: Vec<(Row, Row)> = rows.into_iter().enumerate().map(|(i, r)| (r, agg(i))).collect();
        if let Some(h) = &s.having {
            let mut out = vec![];
            for (r, a) in base { if test(self.eval(h, &Env { up: Some(env), row: &r, agg: &a, win: &[] })?) { out.push((r, a)) } }
            base = out;
        }
        let mut wins: Vec<Vec<Value>> = vec![vec![]; base.len()];
        for w in &s.wins { for (o, v) in wins.iter_mut().zip(self.window(w, &base, env)?) { o.push(v) } }
        let mut out: Vec<Row> = Vec::with_capacity(base.len());
        let mut seen = HashSet::default();
        for ((r, a), w) in base.iter().zip(&wins) {
            let e = Env { up: Some(env), row: r, agg: a, win: w };
            let row: Row = s.proj.iter().map(|b| self.eval(b, &e)).collect::<Res<_>>()?;
            if !s.distinct || seen.insert(Key(row.to_vec())) { out.push(row) }
        }
        Ok(out)
    }
    fn keep(&self, rows: Vec<Row>, f: &B, env: &Env) -> Res<Vec<Row>> {
        let mut out = vec![];
        for r in rows { if test(self.eval(f, &Env::of(&r, Some(env)))?) { out.push(r) } }
        Ok(out)
    }

    fn group(&self, g: &GroupPlan, rows: Vec<Row>, env: &Env) -> Res<(Vec<Row>, Vec<Row>)> {
        let (mut keys, mut out) = (vec![], vec![]);
        let vals = rows.iter().map(|r| { let e = Env::of(r, Some(env)); g.keys.iter().map(|k| self.eval(k, &e)).collect::<Res<Vec<_>>>() }).collect::<Res<Vec<_>>>()?;
        for set in &g.sets {
            let mut index: HashMap<Key, usize> = HashMap::default();
            let mut groups: Vec<(Vec<Value>, Vec<usize>)> = vec![];
            // no keys: one group, even over no rows
            if set.is_empty() { index.insert(Key(vec![]), 0); groups.push((vec![Value::Null; g.keys.len()], vec![])) }
            for (i, v) in vals.iter().enumerate() {
                let k = Key(set.iter().map(|k| v[*k].clone()).collect());
                let n = *index.entry(k).or_insert_with(|| {
                    groups.push(((0..v.len()).map(|j| if set.contains(&j) { v[j].clone() } else { Value::Null }).collect(), vec![]));
                    groups.len() - 1
                });
                groups[n].1.push(i);
            }
            for (k, members) in groups {
                let mut a = vec![];
                for p in &g.aggs {
                    if p.name == "GROUPING" { a.push(Value::Int(p.grouping.iter().fold(0, |n, k| n << 1 | !set.contains(k) as i64))); continue }
                    a.push(self.aggregate(p, members.iter().map(|i| Env::of(&rows[*i], Some(env))))?);
                }
                keys.push(Row::from(k));
                out.push(Row::from(a));
            }
        }
        Ok((keys, out))
    }
    fn agg_args(&self, p: &AggPlan, e: &Env) -> Res<Option<Vec<Value>>> {
        if let Some(f) = &p.filter { if !test(self.eval(f, e)?) { return Ok(None) } }
        p.args.iter().map(|a| self.eval(a, e)).collect::<Res<_>>().map(Some)
    }
    fn aggregate<'e>(&self, p: &AggPlan, rows: impl Iterator<Item = Env<'e>>) -> Res<Value> {
        let mut acc = Acc::new(p.name, p.distinct, p.ty);
        if p.order.is_empty() {
            for e in rows { if let Some(a) = self.agg_args(p, &e)? { acc.add(&a)? } }
        } else {
            let mut v = vec![];
            for e in rows { if let Some(a) = self.agg_args(p, &e)? { v.push((p.order.iter().map(|k| self.eval(&k.0, &e)).collect::<Res<Vec<_>>>()?, a)) } }
            let how: Vec<_> = p.order.iter().map(|k| (k.1, k.2)).collect();
            v.sort_by(|a, b| sort_cmp(&a.0, &b.0, &how));
            for (_, a) in v { acc.add(&a)? }
        }
        acc.finish()
    }

    // ---- FROM ----

    /// The best index for some tests, unless reading the whole table looks cheaper.
    pub(super) fn path<'t>(&self, t: &'t Table, tests: &[B], env: &Env) -> Option<Path<'t>> {
        if tests.is_empty() || (t.uniques.is_empty() && t.indexes.is_empty()) { return None }
        // column, operator, values; an operator of `Eq` may have several values
        let mut found: Vec<(usize, Op, Vec<&B>)> = vec![];
        for b in tests {
            match &b.k {
                BK::Cmp(op, x, y) if *op != Op::Ne => {
                    if let (Some(c), true) = (column(x), fixed(y)) { found.push((c, *op, vec![y])) }
                    else if let (Some(c), true) = (column(y), fixed(x)) { found.push((c, match op { Op::Lt => Op::Gt, Op::Le => Op::Ge, Op::Gt => Op::Lt, Op::Ge => Op::Le, o => *o }, vec![x])) }
                }
                BK::In(x, l) => if let (Some(c), true) = (column(x), l.iter().all(fixed)) { found.push((c, Op::Eq, l.iter().collect())) },
                _ => {}
            }
        }
        if found.is_empty() { return None }
        // an error here may be one the scan would never reach, so let the scan decide
        let inner = Env::of(&[], Some(env));
        let value = |b: &B| self.eval(b, &inner).ok();
        let mut best: Option<Path> = None;
        for index in t.uniques.iter().chain(&t.indexes) {
            let mut keys: Vec<Vec<Value>> = vec![vec![]];
            let (mut lo, mut hi): (Edge, Edge) = (None, None);
            let mut used = 0;
            for c in &index.cols {
                if let Some((_, _, v)) = found.iter().filter(|f| f.0 == *c && f.1 == Op::Eq && f.2.len() * keys.len() <= 1000).min_by_key(|f| f.2.len()) {
                    let mut v = v.iter().map(|b| value(b)).collect::<Option<Vec<_>>>()?;
                    v.retain(|v| !v.is_null());
                    v.sort_by(Value::cmp);
                    v.dedup_by(|a, b| a.cmp(b).is_eq());
                    keys = keys.iter().flat_map(|k| v.iter().map(move |v| k.iter().chain([v]).cloned().collect())).collect();
                    used += 1;
                    continue;
                }
                for (_, op, v) in found.iter().filter(|f| f.0 == *c && f.1 != Op::Eq) {
                    let v = value(v[0])?;
                    if v.is_null() { keys.clear(); used += 1; break }
                    let (e, tighter) = match op { Op::Gt | Op::Ge => (&mut lo, Ordering::Greater), _ => (&mut hi, Ordering::Less) };
                    let allowed = matches!(op, Op::Ge | Op::Le);
                    if e.as_ref().is_none_or(|(w, a)| { let o = v.cmp(w); o == tighter || (o.is_eq() && *a && !allowed) }) { *e = Some((v, allowed)) }
                    used += 1;
                }
                break;
            }
            if used == 0 { continue }
            let p = Path { index, spans: keys.iter().map(|k| index.span(k, &lo, &hi)).filter(|s| s.0 < s.1).collect() };
            if best.as_ref().is_none_or(|b| p.count() < b.count()) { best = Some(p) }
        }
        best.filter(|p| t.rows.len() < 64 || p.count() * 4 < t.rows.len())
    }
    /// If the tests give a value for every column of a unique key: the one row they can find.
    fn one<'t>(&self, t: &'t Table, tests: &[B], env: &Env) -> Option<Option<&'t Keyed>> {
        if tests.is_empty() { return None }
        let inner = Env::of(&[], Some(env));
        let find = |c: usize| tests.iter().find_map(|b| {
            let BK::Cmp(Op::Eq, x, y) = &b.k else { return None };
            let other = if column(x) == Some(c) { y } else if column(y) == Some(c) { x } else { return None };
            if matches!(other.k, BK::Const(_) | BK::Param(..)) { peek(other, &inner, self.params) } else { None }
        });
        'next: for u in &t.uniques {
            let mut key = [&Value::Null; 4];
            if u.cols.is_empty() || u.cols.len() > key.len() { continue }
            for (k, c) in key.iter_mut().zip(&u.cols) { match find(*c) { Some(v) if !v.is_null() => *k = v, Some(_) => return Some(None), None => continue 'next } }
            return Some(u.first(|i| key[i]));
        }
        None
    }
    pub(super) fn scan_each(&self, t: &Table, tests: &[B], env: &Env, mut f: impl FnMut(&Row, u64) -> Res<()>) -> Res<()> {
        if let Some(x) = self.one(t, tests, env) { return match x { Some(x) if self.passes(tests, &x.0, env)? => f(&x.0, x.1), _ => Ok(()) } }
        let mut g = |r: &Row, id: u64| if self.passes(tests, r, env)? { f(r, id) } else { Ok(()) };
        match self.path(t, tests, env) {
            Some(p) => p.spans.iter().try_for_each(|(a, b)| ahead(p.index.tree.range(*a, *b), |x| &x.0, |x| g(&x.0, x.1))),
            None => ahead(t.rows.iter(), |x| &x.0, |x| g(&x.0, x.1)),
        }
    }
    fn scan(&self, t: &Table, ids: bool, tests: &[B], env: &Env) -> Res<Vec<Row>> {
        let mut out = vec![];
        self.scan_each(t, tests, env, |r, id| { out.push(if ids { with_id(r, id) } else { r.clone() }); Ok(()) })?;
        Ok(out)
    }
    /// Roughly how many rows a source has.
    fn guess(&self, f: &FromPlan, env: &Env) -> usize {
        match f {
            FromPlan::One => 1,
            FromPlan::Scan { table, tests, .. } => { let t = &self.db.tables[table]; self.path(t, tests, env).map_or(t.rows.len(), |p| p.count()) }
            FromPlan::Cte(id) => self.ctes.borrow()[id].len(),
            FromPlan::Join { l, r, .. } => self.guess(l, env).max(self.guess(r, env)),
            FromPlan::Map(f, _) => self.guess(f, env),
            _ => usize::MAX,
        }
    }
    pub(super) fn probe<'t, 'p>(&'t self, f: &'p FromPlan, keys: &[&B]) -> Option<Probe<'t, 'p>> {
        let FromPlan::Scan { table, ids, tests } = f else { return None };
        let table: &Table = &self.db.tables[table];
        let cols: Vec<Option<usize>> = keys.iter().map(|k| column(k)).collect();
        table.uniques.iter().chain(&table.indexes).map(|index| Probe { index, keys: index.cols.iter().map_while(|c| cols.iter().position(|k| *k == Some(*c))).collect(), ids: *ids, tests })
            .filter(|p| !p.keys.is_empty()).max_by_key(|p| p.keys.len())
    }
    /// Rows that match one set of join keys on the probe's columns and pass its tests.
    pub(super) fn seek(&self, p: &Probe, keys: &[Value], env: &Env, mut f: impl FnMut(Row) -> Res<()>) -> Res<()> {
        let k: Vec<Value> = p.keys.iter().map(|i| keys[*i].clone()).collect();
        if k.iter().any(Value::is_null) { return Ok(()) }
        ahead(p.index.with(&k), |x| &x.0, |(r, id, _)| {
            let e = Env::of(r, Some(env));
            for b in p.tests { if !self.holds(b, &e)? { return Ok(()) } }
            f(if p.ids { with_id(r, *id) } else { r.clone() })
        })
    }

    pub fn from(&self, f: &FromPlan, env: &Env) -> Res<Vec<Row>> {
        Ok(match f {
            FromPlan::One => vec![Rc::from([])],
            FromPlan::Scan { table, ids, tests } => self.scan(&self.db.tables[table], *ids, tests, env)?,
            FromPlan::Cte(id) => self.ctes.borrow()[id].to_vec(),
            FromPlan::Query(p) => self.run(p, env)?,
            FromPlan::Series(v) => self.series(v.iter().map(|b| self.eval(b, env)).collect::<Res<_>>()?)?,
            FromPlan::Map(f, e) => self.from(f, env)?.into_iter().map(|r| {
                let x = e.iter().map(|b| self.eval(b, &Env::of(&r, Some(env)))).collect::<Res<Vec<_>>>()?;
                Ok(r.iter().cloned().chain(x).collect())
            }).collect::<Res<_>>()?,
            FromPlan::Join { l, r, kind, lateral, eq, rest, lw, rw } => {
                if *kind == JoinKind::Inner && !*lateral { if let Some(rows) = self.inner(f, env, None)? { return Ok(rows) } }
                let (xs, ys): (Vec<&B>, Vec<&B>) = eq.iter().map(|(x, y)| (x, y)).unzip();
                let same = |ks: &[Value], row: &Row, side: &[&B]| -> Res<bool> {
                    let e = Env::of(row, Some(env));
                    for (k, b) in ks.iter().zip(side) { let v = self.eval(b, &e)?; if v.is_null() || k.cmp(&v).is_ne() { return Ok(false) } }
                    Ok(true)
                };
                let keys = |row: &Row, side: &[&B]| -> Res<Vec<Value>> { let e = Env::of(row, Some(env)); side.iter().map(|b| self.eval(b, &e)).collect() };
                let left = self.from(l, env)?;
                let mut out: Vec<Row> = vec![];
                let glue = |a: &[Value], b: &[Value]| -> Row { a.iter().chain(b).cloned().collect() };
                let ln: Vec<Value> = vec![Value::Null; *lw];
                let rn: Vec<Value> = vec![Value::Null; *rw];
                let ok = |row: &Row| -> Res<bool> { rest.as_ref().map_or(Ok(true), |c| self.eval(c, &Env::of(row, Some(env))).map(test)) };
                if *lateral {
                    for a in &left {
                        let e = Env::of(a, Some(env));
                        let mut hit = false;
                        for b in self.from(r, &e)? {
                            let row = glue(a, &b);
                            // the equality keys were split off for hashing; test them directly
                            let mut same = true;
                            for (x, y) in eq { let (x, y) = (self.eval(x, &e)?, self.eval(y, &Env::of(&b, Some(env)))?); same &= !x.is_null() && !y.is_null() && x.cmp(&y).is_eq() }
                            if same && ok(&row)? { hit = true; out.push(row) }
                        }
                        if !hit && *kind == JoinKind::Left { out.push(glue(a, &rn)) }
                    }
                    return Ok(out);
                }
                if *kind == JoinKind::Left && !eq.is_empty() {
                    if let Some(p) = self.probe(r, &ys).filter(|_| left.len() < self.guess(r, env) / 4) {
                        for a in &left {
                            let k = keys(a, &xs)?;
                            let mut hit = false;
                            if !k.iter().any(Value::is_null) {
                                self.seek(&p, &k, env, |b| {
                                    if p.keys.len() < eq.len() && !same(&k, &b, &ys)? { return Ok(()) }
                                    let row = glue(a, &b);
                                    if ok(&row)? { hit = true; out.push(row); if out.len() > MAX_ROWS { return err("54000", format!("join passed {MAX_ROWS} rows")) } }
                                    Ok(())
                                })?;
                            }
                            if !hit { out.push(glue(a, &rn)) }
                        }
                        return Ok(out);
                    }
                }
                let right = self.from(r, env)?;
                let mut used = vec![false; right.len()];
                let all: Vec<usize> = (0..right.len()).collect();
                let mut index: HashMap<Key, Vec<usize>> = HashMap::default();
                if !eq.is_empty() {
                    for (i, b) in right.iter().enumerate() {
                        let e = Env::of(b, Some(env));
                        let k = eq.iter().map(|(_, y)| self.eval(y, &e)).collect::<Res<Vec<_>>>()?;
                        if !k.iter().any(Value::is_null) { index.entry(Key(k)).or_default().push(i) }
                    }
                }
                let empty = vec![];
                for a in &left {
                    let cand = if eq.is_empty() { &all } else {
                        let e = Env::of(a, Some(env));
                        index.get(&Key(eq.iter().map(|(x, _)| self.eval(x, &e)).collect::<Res<_>>()?)).unwrap_or(&empty)
                    };
                    let mut hit = false;
                    for &i in cand {
                        let row = glue(a, &right[i]);
                        if ok(&row)? { hit = true; used[i] = true; out.push(row); if out.len() > MAX_ROWS { return err("54000", format!("join passed {MAX_ROWS} rows")) } }
                    }
                    if !hit && matches!(kind, JoinKind::Left | JoinKind::Full) { out.push(glue(a, &rn)) }
                }
                if matches!(kind, JoinKind::Right | JoinKind::Full) { for (b, u) in right.iter().zip(&used) { if !u { out.push(glue(&ln, b)) } } }
                out
            }
        })
    }
    fn series(&self, v: Vec<Value>) -> Res<Vec<Row>> {
        if v.iter().any(Value::is_null) { return Ok(vec![]) }
        let mut out = vec![];
        let one = v.get(2).cloned().unwrap_or(Value::Int(1));
        let sign = match &one { Value::Iv(i) => i.span().signum() as i64, x => x.dec().m.signum() as i64 };
        if sign == 0 { return err("22023", "GENERATE_SERIES step must not be zero") }
        let mut x = v[0].clone();
        while if sign > 0 { x.cmp(&v[1]).is_le() } else { x.cmp(&v[1]).is_ge() } {
            out.push(Row::from([x.clone()]));
            if out.len() > MAX_ROWS { return err("54000", format!("GENERATE_SERIES passed {MAX_ROWS} rows")) }
            x = match (&x, &one) { (Value::Int(a), Value::Int(b)) => match a.checked_add(*b) { Some(i) => Value::Int(i), None => break }, (Value::Ts(t), Value::Iv(i)) => Value::Ts(add_interval(*t, **i)), (a, b) => Value::num(a.dec().add(b.dec())?) };
        }
        Ok(out)
    }

    // ---- window functions ----

    fn window(&self, w: &WinPlan, rows: &[(Row, Row)], env: &Env) -> Res<Vec<Value>> {
        let env_of = |i: usize| Env { up: Some(env), row: &rows[i].0, agg: &rows[i].1, win: &[] };
        let how: Vec<_> = w.order.iter().map(|k| (k.1, k.2)).collect();
        let mut parts: Vec<Vec<(Vec<Value>, usize)>> = vec![];
        let mut index: HashMap<Key, usize> = HashMap::default();
        for i in 0..rows.len() {
            let e = env_of(i);
            let k = Key(w.partition.iter().map(|b| self.eval(b, &e)).collect::<Res<_>>()?);
            let o = w.order.iter().map(|b| self.eval(&b.0, &e)).collect::<Res<Vec<_>>>()?;
            let n = *index.entry(k).or_insert_with(|| { parts.push(vec![]); parts.len() - 1 });
            parts[n].push((o, i));
        }
        let mut out = vec![Value::Null; rows.len()];
        for p in &mut parts {
            p.sort_by(|a, b| sort_cmp(&a.0, &b.0, &how));
            let n = p.len();
            // peer groups
            let mut start = vec![0; n];
            let mut group = vec![0; n];
            for i in 1..n { let same = sort_cmp(&p[i].0, &p[i - 1].0, &how).is_eq(); start[i] = if same { start[i - 1] } else { i }; group[i] = group[i - 1] + !same as usize }
            let mut end = vec![n; n];
            for i in (0..n.saturating_sub(1)).rev() { end[i] = if group[i] == group[i + 1] { end[i + 1] } else { i + 1 } }
            let groups = group.last().map_or(0, |g| g + 1);
            let first_of: Vec<usize> = (0..n).filter(|i| start[*i] == *i).collect();
            let arg = |k: usize, i: usize| self.eval(&w.args[k], &env_of(p[i].1));
            // running aggregate, for frames that only grow
            let grows = w.from == BoundPlan::Start && w.exclude == Exclude::None;
            let mut acc = w.agg.as_ref().map(|a| Acc::new(a.name, false, a.ty));
            let mut done = 0;
            for i in 0..n {
                let v = match w.func {
                    "ROW_NUMBER" => Value::Int(i as i64 + 1),
                    "RANK" => Value::Int(start[i] as i64 + 1),
                    "DENSE_RANK" => Value::Int(group[i] as i64 + 1),
                    "PERCENT_RANK" => Value::Dbl(if n > 1 { start[i] as f64 / (n - 1) as f64 } else { 0.0 }),
                    "CUME_DIST" => Value::Dbl(end[i] as f64 / n as f64),
                    "NTILE" => {
                        let t = arg(0, 0)?;
                        if t.is_null() { Value::Null } else {
                            let t = t.int();
                            if t <= 0 { return err("22014", "NTILE needs a positive number") }
                            let (t, q, r) = (t as usize, n / t as usize, n % t as usize);
                            Value::Int(if t > n || i < r * (q + 1) { i / (q + 1) } else { r + (i - r * (q + 1)) / q } as i64 + 1)
                        }
                    }
                    "LAG" | "LEAD" => {
                        let k = if w.args.len() > 1 { arg(1, i)? } else { Value::Int(1) };
                        if k.is_null() { Value::Null } else {
                            let j = if w.func == "LAG" { i as i64 - k.int() } else { i as i64 + k.int() };
                            if (0..n as i64).contains(&j) { arg(0, j as usize)? } else if w.args.len() > 2 { arg(2, i)? } else { Value::Null }
                        }
                    }
                    _ => {
                        let lo = self.edge(w, &w.from, false, i, p, &start, &end, &group, groups, &first_of, env)?;
                        let hi = self.edge(w, &w.to, true, i, p, &start, &end, &group, groups, &first_of, env)?;
                        let hi = hi.max(lo);
                        let inside = |j: &usize| match w.exclude { Exclude::None => true, Exclude::Current => *j != i, Exclude::Group => group[*j] != group[i], Exclude::Ties => *j == i || group[*j] != group[i] };
                        match w.func {
                            "AGG" => {
                                let a = w.agg.as_ref().unwrap();
                                if grows {
                                    let acc = acc.as_mut().unwrap();
                                    while done < hi { if let Some(v) = self.agg_args(a, &env_of(p[done].1))? { acc.add(&v)? } done += 1 }
                                    acc.finish()?
                                } else { self.aggregate(a, (lo..hi).filter(inside).map(|j| env_of(p[j].1)))? }
                            }
                            f => {
                                let j = match f {
                                    "FIRST_VALUE" => (lo..hi).find(inside),
                                    "LAST_VALUE" => (lo..hi).rev().find(inside),
                                    _ => {
                                        let k = arg(1, i)?;
                                        if k.is_null() { None } else { if k.int() <= 0 { return err("22016", "NTH_VALUE needs a positive number") } (lo..hi).filter(inside).nth(k.int() as usize - 1) }
                                    }
                                };
                                j.map_or(Ok(Value::Null), |j| arg(0, j))?
                            }
                        }
                    }
                };
                out[p[i].1] = v;
            }
        }
        Ok(out)
    }
    /// One end of row `i`'s frame, as a half-open bound.
    #[allow(clippy::too_many_arguments)]
    fn edge(&self, w: &WinPlan, b: &BoundPlan, is_end: bool, i: usize, p: &[(Vec<Value>, usize)], start: &[usize], end: &[usize], group: &[usize], groups: usize, first_of: &[usize], env: &Env) -> Res<usize> {
        let n = p.len();
        let (off, fwd) = match b {
            BoundPlan::Start => return Ok(0),
            BoundPlan::End => return Ok(n),
            BoundPlan::Current => return Ok(match w.unit { Unit::Rows => i + is_end as usize, _ => if is_end { end[i] } else { start[i] } }),
            BoundPlan::Preceding(e) => (e, false),
            BoundPlan::Following(e) => (e, true),
        };
        let v = self.eval(off, &Env::of(&[], Some(env)))?;
        let negative = match &v { Value::Null => return err("22013", "window frame offset must not be NULL"), Value::Iv(i) => i.span() < 0, Value::Dbl(f) => *f < 0.0, v => v.dec().m < 0 };
        if negative { return err("22013", "window frame offset must not be negative") }
        let k = v.int();
        Ok(match w.unit {
            Unit::Rows => (if fwd { (i as i64).saturating_add(k) } else { i as i64 - k }.saturating_add(is_end as i64)).clamp(0, n as i64) as usize,
            Unit::Groups => {
                let g = if fwd { (group[i] as i64).saturating_add(k) } else { group[i] as i64 - k }.saturating_add(is_end as i64);
                if g <= 0 { 0 } else if g as usize >= groups { n } else { first_of[g as usize] }
            }
            Unit::Range => {
                let x = &p[i].0[0];
                if x.is_null() { return Ok(if is_end { end[i] } else { start[i] }) }
                let (desc, ty) = (w.order[0].1, w.order[0].0.ty);
                let op = if fwd != desc { Op::Add } else { Op::Sub };
                let lim = match x { Value::Date(d) => arith(op, Value::Ts(*d as i64 * DAY), v, Type::Timestamp)?, x => arith(op, x.clone(), v, ty)? };
                let val = |v: &Value| if let Value::Date(d) = v { Value::Ts(*d as i64 * DAY) } else { v.clone() };
                // position of each row relative to the limit, in sort order
                let before = |v: &Value| -> bool {
                    if v.is_null() { return w.order[0].2 }
                    let o = val(v).cmp(&lim);
                    let o = if desc { o.reverse() } else { o };
                    o.is_lt() || (is_end && o.is_eq())
                };
                p.partition_point(|r| before(&r.0[0]))
            }
        })
    }
}

fn with_id(r: &Row, id: u64) -> Row { r.iter().cloned().chain([Value::Int(id as i64)]).collect() }

fn set_op(op: SetOp, all: bool, l: Vec<Row>, r: Vec<Row>) -> Vec<Row> {
    let key = |r: &Row| Key(r.to_vec());
    let mut n: HashMap<Key, i64> = HashMap::default();
    match (op, all) {
        (SetOp::Union, true) => l.into_iter().chain(r).collect(),
        (SetOp::Union, false) => { let mut s = HashSet::default(); l.into_iter().chain(r).filter(|r| s.insert(key(r))).collect() }
        (_, true) => {
            for x in &r { *n.entry(key(x)).or_default() += 1 }
            l.into_iter().filter(|x| { let c = n.entry(key(x)).or_default(); *c -= 1; (*c >= 0) == (op == SetOp::Intersect) }).collect()
        }
        _ => {
            for x in &r { n.insert(key(x), 1); }
            let mut s = HashSet::default();
            l.into_iter().filter(|x| n.contains_key(&key(x)) == (op == SetOp::Intersect) && s.insert(key(x))).collect()
        }
    }
}

fn whole(op: Op, x: i64, y: i64, t: Type) -> Res<i64> {
    if y == 0 && matches!(op, Op::Div | Op::Mod) { return div0() }
    let r = match op { Op::Add => x.checked_add(y), Op::Sub => x.checked_sub(y), Op::Mul => x.checked_mul(y), Op::Div => x.checked_div(y), _ => Some(x.wrapping_rem(y)) };
    let top = match t { Type::SmallInt => i16::MAX as i64, Type::Int => i32::MAX as i64, _ => i64::MAX };
    match r { Some(i) if (-top - 1..=top).contains(&i) => Ok(i), _ => check_int(None, t).map(|v| v.int()) }
}
pub fn arith(op: Op, a: Value, b: Value, t: Type) -> Res<Value> {
    use Value::*;
    let over = |f: f64| if f.is_infinite() && a.f64().is_finite() && b.f64().is_finite() { err("22003", "value out of range: overflow") } else { Ok(Dbl(if t == Type::Real { f as f32 as f64 } else { f })) };
    Ok(match (op, &a, &b) {
        (Op::Concat, ..) => Value::concat(a.text(), b.text()),
        (Op::Pow, ..) => func::power(a.f64(), b.f64())?,
        (Op::Add, Date(d), Int(i)) | (Op::Sub, Date(d), Int(i)) => match i32::try_from(if op == Op::Add { *d as i64 + i } else { *d as i64 - i }) { Ok(d) => Date(d), Err(_) => return err("22008", "date out of range") },
        (Op::Sub, Date(x), Date(y)) => Int(*x as i64 - *y as i64),
        (Op::Sub, Ts(x), Ts(y)) => { let d = x - y; Value::iv(Interval { months: 0, days: (d / DAY) as i32, us: d % DAY }) }
        (Op::Add, Ts(x), Iv(i)) => Ts(add_interval(*x, **i)),
        (Op::Sub, Ts(x), Iv(i)) => Ts(add_interval(*x, i.neg())),
        (Op::Add, Time(x), Iv(i)) => Time((x + i.us).rem_euclid(DAY)),
        (Op::Sub, Time(x), Iv(i)) => Time((x - i.us).rem_euclid(DAY)),
        (Op::Sub, Time(x), Time(y)) => Value::iv(Interval { months: 0, days: 0, us: x - y }),
        (Op::Add, Iv(x), Iv(y)) => Value::iv(x.add(**y)),
        (Op::Sub, Iv(x), Iv(y)) => Value::iv(x.add(y.neg())),
        (Op::Mul, Iv(x), _) => Value::iv(x.scale(b.f64())),
        (Op::Div, Iv(x), _) => { if b.f64() == 0.0 { return div0() } Value::iv(x.scale(1.0 / b.f64())) }
        (_, Int(x), Int(y)) if !matches!(t, Type::Numeric(_)) => Int(whole(op, *x, *y, t)?),
        (_, Dbl(x), Dbl(y)) => match op {
            Op::Add => over(x + y)?, Op::Sub => over(x - y)?, Op::Mul => over(x * y)?,
            _ => { if *y == 0.0 { return div0() } over(x / y)? }
        },
        _ => { let (x, y) = (a.dec(), b.dec()); Value::num(match op { Op::Add => x.add(y)?, Op::Sub => x.sub(y)?, Op::Mul => x.mul(y)?, Op::Div => x.div(y)?, _ => x.rem(y)? }) }
    })
}
