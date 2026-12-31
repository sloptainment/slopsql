//! Runs plans. Everything is materialized; joins hash when they can.
use super::ast::{Exclude, JoinKind, Op, SetOp, Unit};
use super::bind::*;
use super::func::{self, Acc};
use super::value::*;
use super::Db;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub type Row = Rc<[Value]>;

/// The current row, its aggregates and window results, and the enclosing query's.
#[derive(Clone, Copy)]
pub struct Env<'a> { pub up: Option<&'a Env<'a>>, pub row: &'a [Value], pub agg: &'a [Value], pub win: &'a [Value] }
impl<'a> Env<'a> {
    pub fn root() -> Env<'static> { Env { up: None, row: &[], agg: &[], win: &[] } }
    pub fn of(row: &'a [Value], up: Option<&'a Env<'a>>) -> Env<'a> { Env { up, row, agg: &[], win: &[] } }
}

struct Cached { rows: Vec<Row>, set: Option<HashSet<Key>>, nulls: bool }
pub struct Ctx<'a> { pub db: &'a Db, ctes: RefCell<HashMap<usize, Rc<Vec<Row>>>>, cache: RefCell<HashMap<usize, Rc<Cached>>>, pub now: i64 }

const MAX_ROWS: usize = 50_000_000;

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

impl<'a> Ctx<'a> {
    pub fn new(db: &'a Db, now: i64) -> Self { Ctx { db, ctes: Default::default(), cache: Default::default(), now } }

    // ---- expressions ----

    pub fn eval(&self, b: &B, env: &Env) -> Res<Value> {
        use Value::*;
        Ok(match &b.k {
            BK::Const(v) => v.clone(),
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
            BK::Neg(x) => match self.eval(x, env)? { Null => Null, Int(i) => check_int(i.checked_neg(), b.ty)?, Num(d) => Num(Dec { m: -d.m, s: d.s }), Dbl(f) => Dbl(-f), Iv(i) => Iv(i.neg()), v => v },
            BK::Cmp(op, x, y) => {
                let (x, y) = (self.eval(x, env)?, self.eval(y, env)?);
                if x.is_null() || y.is_null() { Null } else { Bool(holds(*op, x.cmp(&y))) }
            }
            BK::Arith(op, x, y) => { let (x, y) = (self.eval(x, env)?, self.eval(y, env)?); if x.is_null() || y.is_null() { Null } else { arith(*op, x, y, b.ty)? } }
            BK::IsNull(x) => Bool(self.eval(x, env)?.is_null()),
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
            BK::Func(n, a) => { let v = a.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?; func::call(n, &v, |i| a[i].ty, self.now)? }
            BK::Extreme(max, a) => {
                // SQL:2023: any NULL argument makes the result NULL
                let v = a.iter().map(|x| self.eval(x, env)).collect::<Res<Vec<_>>>()?;
                if v.iter().any(Value::is_null) { Null } else { v.into_iter().reduce(|a, b| if b.cmp(&a) == if *max { Ordering::Greater } else { Ordering::Less } { b } else { a }).unwrap() }
            }
            BK::Sub(s) => self.sub(s, env)?,
        })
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
                let mut seen: HashSet<Key> = HashSet::new();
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

    pub fn run(&self, p: &Plan, env: &Env) -> Res<Vec<Row>> {
        self.ctes(&p.ctes, env)?;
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
            let mut seen = HashSet::new();
            let mut keep = vec![];
            for r in &rows { let e = Env::of(r, Some(env)); keep.push(seen.insert(Key(p.distinct_on.iter().map(|k| self.eval(k, &e)).collect::<Res<_>>()?))) }
            let mut it = keep.iter();
            rows.retain(|_| *it.next().unwrap());
            let mut it = keep.iter();
            keys.retain(|_| *it.next().unwrap());
        }
        let count = |b: &Option<B>, what: &str| -> Res<Option<usize>> {
            Ok(match b.as_ref().map(|b| self.eval(b, env)).transpose()? { None | Some(Value::Null) => None, Some(v) if v.int() < 0 => return err("2201W", format!("{what} must not be negative")), Some(v) => Some(v.int() as usize) })
        };
        let skip = count(&p.offset, "OFFSET")?.unwrap_or(0).min(rows.len());
        let mut end = count(&p.limit, "LIMIT")?.map_or(rows.len(), |n| n.saturating_add(skip).min(rows.len()));
        if p.ties && end > skip { while end < rows.len() && sort_cmp(&keys[end], &keys[end - 1], &how).is_eq() { end += 1 } }
        rows.truncate(end);
        rows.drain(..skip.min(rows.len()));
        let w = p.cols.len();
        if rows.first().is_some_and(|r| r.len() > w) { rows = rows.into_iter().map(|r| r[..w].into()).collect() }
        Ok(rows)
    }

    fn select(&self, s: &SelectPlan, env: &Env) -> Res<Vec<Row>> {
        let mut rows = self.from(&s.from, env)?;
        if let Some(f) = &s.filter { rows = self.keep(rows, f, env)? }
        let mut aggs: Vec<Row> = vec![];
        if let Some(g) = &s.group {
            (rows, aggs) = self.group(g, rows, env)?;
        }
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
        let mut seen = HashSet::new();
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
            let mut index: HashMap<Key, usize> = HashMap::new();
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

    pub fn from(&self, f: &FromPlan, env: &Env) -> Res<Vec<Row>> {
        Ok(match f {
            FromPlan::One => vec![Rc::from([])],
            FromPlan::Table(n) => self.db.tables[n].rows.clone(),
            FromPlan::Numbered(n) => self.db.tables[n].rows.iter().enumerate().map(|(i, r)| r.iter().cloned().chain([Value::Int(i as i64)]).collect()).collect(),
            FromPlan::Cte(id) => self.ctes.borrow()[id].to_vec(),
            FromPlan::Query(p) => self.run(p, env)?,
            FromPlan::Series(v) => self.series(v.iter().map(|b| self.eval(b, env)).collect::<Res<_>>()?)?,
            FromPlan::Map(f, e) => self.from(f, env)?.into_iter().map(|r| {
                let x = e.iter().map(|b| self.eval(b, &Env::of(&r, Some(env)))).collect::<Res<Vec<_>>>()?;
                Ok(r.iter().cloned().chain(x).collect())
            }).collect::<Res<_>>()?,
            FromPlan::Join { l, r, kind, lateral, eq, rest, lw, rw } => {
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
                let right = self.from(r, env)?;
                let mut used = vec![false; right.len()];
                let all: Vec<usize> = (0..right.len()).collect();
                let mut index: HashMap<Key, Vec<usize>> = HashMap::new();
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
            x = match (&x, &one) { (Value::Int(a), Value::Int(b)) => match a.checked_add(*b) { Some(i) => Value::Int(i), None => break }, (Value::Ts(t), Value::Iv(i)) => Value::Ts(add_interval(*t, *i)), (a, b) => Value::Num(a.dec().add(b.dec())?) };
        }
        Ok(out)
    }

    // ---- window functions ----

    fn window(&self, w: &WinPlan, rows: &[(Row, Row)], env: &Env) -> Res<Vec<Value>> {
        let env_of = |i: usize| Env { up: Some(env), row: &rows[i].0, agg: &rows[i].1, win: &[] };
        let how: Vec<_> = w.order.iter().map(|k| (k.1, k.2)).collect();
        let mut parts: Vec<Vec<(Vec<Value>, usize)>> = vec![];
        let mut index: HashMap<Key, usize> = HashMap::new();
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

fn set_op(op: SetOp, all: bool, l: Vec<Row>, r: Vec<Row>) -> Vec<Row> {
    let key = |r: &Row| Key(r.to_vec());
    let mut n: HashMap<Key, i64> = HashMap::new();
    match (op, all) {
        (SetOp::Union, true) => l.into_iter().chain(r).collect(),
        (SetOp::Union, false) => { let mut s = HashSet::new(); l.into_iter().chain(r).filter(|r| s.insert(key(r))).collect() }
        (_, true) => {
            for x in &r { *n.entry(key(x)).or_default() += 1 }
            l.into_iter().filter(|x| { let c = n.entry(key(x)).or_default(); *c -= 1; (*c >= 0) == (op == SetOp::Intersect) }).collect()
        }
        _ => {
            for x in &r { n.insert(key(x), 1); }
            let mut s = HashSet::new();
            l.into_iter().filter(|x| n.contains_key(&key(x)) == (op == SetOp::Intersect) && s.insert(key(x))).collect()
        }
    }
}

pub fn arith(op: Op, a: Value, b: Value, t: Type) -> Res<Value> {
    use Value::*;
    let over = |f: f64| if f.is_infinite() && a.f64().is_finite() && b.f64().is_finite() { err("22003", "value out of range: overflow") } else { Ok(Dbl(if t == Type::Real { f as f32 as f64 } else { f })) };
    Ok(match (op, &a, &b) {
        (Op::Concat, ..) => Value::str(format!("{}{}", a.text(), b.text())),
        (Op::Pow, ..) => func::power(a.f64(), b.f64())?,
        (Op::Add, Date(d), Int(i)) | (Op::Sub, Date(d), Int(i)) => match i32::try_from(if op == Op::Add { *d as i64 + i } else { *d as i64 - i }) { Ok(d) => Date(d), Err(_) => return err("22008", "date out of range") },
        (Op::Sub, Date(x), Date(y)) => Int(*x as i64 - *y as i64),
        (Op::Sub, Ts(x), Ts(y)) => { let d = x - y; Iv(Interval { months: 0, days: (d / DAY) as i32, us: d % DAY }) }
        (Op::Add, Ts(x), Iv(i)) => Ts(add_interval(*x, *i)),
        (Op::Sub, Ts(x), Iv(i)) => Ts(add_interval(*x, i.neg())),
        (Op::Add, Time(x), Iv(i)) => Time((x + i.us).rem_euclid(DAY)),
        (Op::Sub, Time(x), Iv(i)) => Time((x - i.us).rem_euclid(DAY)),
        (Op::Sub, Time(x), Time(y)) => Iv(Interval { months: 0, days: 0, us: x - y }),
        (Op::Add, Iv(x), Iv(y)) => Iv(x.add(*y)),
        (Op::Sub, Iv(x), Iv(y)) => Iv(x.add(y.neg())),
        (Op::Mul, Iv(x), _) => Iv(x.scale(b.f64())),
        (Op::Div, Iv(x), _) => { if b.f64() == 0.0 { return div0() } Iv(x.scale(1.0 / b.f64())) }
        (_, Int(x), Int(y)) if !matches!(t, Type::Numeric(_)) => {
            if *y == 0 && matches!(op, Op::Div | Op::Mod) { return div0() }
            check_int(match op { Op::Add => x.checked_add(*y), Op::Sub => x.checked_sub(*y), Op::Mul => x.checked_mul(*y), Op::Div => x.checked_div(*y), _ => Some(x.wrapping_rem(*y)) }, t)?
        }
        (_, Dbl(x), Dbl(y)) => match op {
            Op::Add => over(x + y)?, Op::Sub => over(x - y)?, Op::Mul => over(x * y)?,
            _ => { if *y == 0.0 { return div0() } over(x / y)? }
        },
        _ => { let (x, y) = (a.dec(), b.dec()); Num(match op { Op::Add => x.add(y)?, Op::Sub => x.sub(y)?, Op::Mul => x.mul(y)?, Op::Div => x.div(y)?, _ => x.rem(y)? }) }
    })
}
