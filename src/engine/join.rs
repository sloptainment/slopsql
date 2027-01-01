//! Inner joins, in whatever order looks cheapest.
//!
//! A run of inner joins is flattened into its sources and conditions. Sizes come from the indexes
//! themselves, which can count a range without reading it, and otherwise from small samples. The
//! order is chosen one source at a time, each time knowing exactly how many rows there are so
//! far, so a bad estimate does not spoil the rest. The result has its columns in the written order.
use super::ast::{JoinKind, Op};
use super::bind::*;
use super::exec::*;
use super::value::*;
use super::Table;
use std::rc::Rc;

/// An output column: a source's column as `pack(source, column)`, or computed from such columns.
#[derive(Clone)]
enum Out { Col(usize), Expr(B) }
const LOW: usize = (1 << 32) - 1;
fn pack(leaf: usize, col: usize) -> usize { leaf << 32 | col }

#[derive(Default)]
struct Flat<'p> {
    leaves: Vec<(&'p FromPlan, usize)>,
    conds: Vec<B>,
    /// conditions with a subquery that refers to this row, which needs the row as it was written
    late: Vec<&'p B>,
}

fn subst(b: &B, cols: &[Out]) -> B {
    let mut b = b.clone();
    refs(&mut b, &mut |x| if let BK::Ref(0, Src::Row, i) = x.k { match &cols[i] { Out::Col(p) => x.k = BK::Ref(0, Src::Row, *p), Out::Expr(e) => *x = e.clone() } });
    b
}
/// Flattens `f`, of width `w`; `first` if it starts at the first output column.
fn flatten<'p>(f: &'p FromPlan, w: usize, first: bool, o: &mut Flat<'p>) -> Vec<Out> {
    match f {
        FromPlan::Join { l, r, kind: JoinKind::Inner, lateral: false, eq, rest, lw, rw } => {
            let mut c = vec![];
            if let Some(r) = rest { split(r, &mut c) }
            if first || c.iter().all(|c| self_contained(c)) {
                let mut cols = flatten(l, *lw, first, o);
                let right = flatten(r, *rw, false, o);
                for (x, y) in eq { o.conds.push(B { ty: Type::Bool, k: BK::Cmp(Op::Eq, Box::new(subst(x, &cols)), Box::new(subst(y, &right))) }) }
                cols.extend(right);
                for c in c { if self_contained(c) { o.conds.push(subst(c, &cols)) } else { o.late.push(c) } }
                return cols;
            }
        }
        FromPlan::Map(f, e) if e.iter().all(self_contained) => {
            if let FromPlan::Join { kind: JoinKind::Inner, lateral: false, lw, rw, .. } = &**f {
                let mut cols = flatten(f, lw + rw, first, o);
                let more: Vec<Out> = e.iter().map(|e| { let e = subst(e, &cols); match e.k { BK::Ref(0, Src::Row, p) => Out::Col(p), _ => Out::Expr(e) } }).collect();
                cols.extend(more);
                return cols;
            }
        }
        _ => {}
    }
    o.leaves.push((f, w));
    (0..w).map(|i| Out::Col(pack(o.leaves.len() - 1, i))).collect()
}
fn split<'p>(b: &'p B, out: &mut Vec<&'p B>) { if let BK::And(x, y) = &b.k { split(x, out); split(y, out) } else { out.push(b) } }
/// The sources an expression uses, as bits.
fn uses(b: &B) -> u64 { let mut m = 0; walk(b, &mut |x| if let BK::Ref(0, Src::Row, i) = x.k { m |= 1 << (i >> 32) }); m }

/// What is known about a source. All counts are rows.
struct Leaf<'t> { table: Option<&'t Table>, /** after its own tests */ rows: f64, /** read to get them */ scan: f64, /** before any test */ base: f64, made: Option<Vec<Row>> }
/// A condition `x = y` between sources: for each side, its sources, how many different values it
/// has, and whether an index starts with it.
struct Edge { side: [u64; 2], values: [f64; 2], lead: [bool; 2] }
struct Cond { b: B, uses: u64, edge: Option<Edge> }

/// Reading one row through an index, against reading it in a scan.
const SEEK: f64 = 10.0;

struct Model<'x, 't> { leaves: &'x [Leaf<'t>], conds: &'x [Cond] }
impl Model<'_, '_> {
    /// Cost of joining source `j` to `l` rows made of the sources in `set`, by index and without,
    /// and how many rows come out.
    fn step(&self, set: u64, l: f64, j: usize) -> (f64, f64, f64) {
        let (me, f) = (1u64 << j, &self.leaves[j]);
        let (mut same, mut other, mut joined, mut lead) = (1.0f64, 1.0f64, false, false);
        for c in self.conds {
            if c.uses & me == 0 || c.uses & !(set | me) != 0 || c.uses == me { continue }
            match &c.edge {
                Some(e) if e.side[0] == me || e.side[1] == me => {
                    let k = (e.side[1] == me) as usize;
                    same /= e.values[0].max(e.values[1]).max(1.0);
                    joined = true;
                    lead |= e.lead[k];
                }
                _ => other /= 3.0,
            }
        }
        // however many columns are compared, expect a match somewhere in the source
        same = same.max(1.0 / f.base.max(1.0));
        let out = l * f.rows * same * other;
        let plain = f.scan + if joined { 2.0 * f.rows + 1.5 * l } else { l * f.rows };
        let seek = if lead { l * (SEEK + 3.0 * f.base * same) } else { f64::INFINITY };
        (seek, plain, out)
    }
    /// Total cost of joining everything else, always taking the cheapest next step.
    fn finish(&self, mut set: u64, mut l: f64) -> f64 {
        let mut total = 0.0;
        while let Some((j, c, out)) = self.cheapest(set, l) { total += c; l = out; set |= 1 << j }
        total
    }
    fn cheapest(&self, set: u64, l: f64) -> Option<(usize, f64, f64)> {
        (0..self.leaves.len()).filter(|j| set >> j & 1 == 0).map(|j| { let (a, b, out) = self.step(set, l, j); (j, a.min(b) + 1.5 * out, out) }).min_by(|a, b| a.1.total_cmp(&b.1))
    }
    fn next(&self, set: u64, l: f64) -> Option<usize> {
        if self.leaves.len() > 8 { return self.cheapest(set, l).map(|x| x.0) }
        let left = (0..self.leaves.len()).filter(|j| set >> j & 1 == 0);
        left.map(|j| { let (a, b, out) = self.step(set, l, j); (j, a.min(b) + 1.5 * out + self.finish(set | 1 << j, out)) }).min_by(|a, b| a.1.total_cmp(&b.1)).map(|x| x.0)
    }
    fn first(&self) -> usize {
        (0..self.leaves.len()).map(|j| (j, self.leaves[j].scan + self.leaves[j].rows + self.finish(1 << j, self.leaves[j].rows))).min_by(|a, b| a.1.total_cmp(&b.1)).unwrap().0
    }
}

/// How many different values `n` rows have, from `d` distinct ones of `s` sampled, `once` of them seen once.
fn distinct(n: f64, s: f64, d: f64, once: f64) -> f64 { if s >= n { d } else { (s * d / (s - once + once * s / n)).clamp(d, n) } }

impl Ctx<'_> {
    /// Runs a tree of inner joins. `None` if it has too many sources. With a `sink`, rows may go
    /// there instead of being returned, and then only with the columns it says it needs.
    pub(super) fn inner(&self, f: &FromPlan, env: &Env, mut sink: Option<(Option<&[bool]>, Sink)>) -> Res<Option<Vec<Row>>> {
        let FromPlan::Join { lw, rw, .. } = f else { return Ok(None) };
        let mut flat = Flat::default();
        let cols = flatten(f, lw + rw, true, &mut flat);
        if flat.leaves.len() > 60 { return Ok(None) }
        let mut leaves = vec![];
        for (f, _) in &flat.leaves {
            leaves.push(match f {
                FromPlan::Scan { table, tests, .. } => {
                    let t: &Table = &self.db.tables[table];
                    let (rows, scan) = self.estimate(t, tests, env);
                    Leaf { table: Some(t), rows, scan, base: t.rows.len() as f64, made: None }
                }
                f => {
                    let r = self.from(f, env)?;
                    if r.is_empty() { return Ok(Some(vec![])) }
                    Leaf { table: None, rows: r.len() as f64, scan: 0.0, base: r.len() as f64, made: Some(r) }
                }
            });
        }
        let conds: Vec<Cond> = flat.conds.into_iter().map(|b| {
            let edge = match &b.k {
                BK::Cmp(Op::Eq, x, y) if uses(x) != 0 && uses(y) != 0 && uses(x) & uses(y) == 0 => {
                    let (a, b) = (self.values(&leaves, x), self.values(&leaves, y));
                    Some(Edge { side: [uses(x), uses(y)], values: [a.0, b.0], lead: [a.1, b.1] })
                }
                _ => None,
            };
            Cond { uses: uses(&b), b, edge }
        }).collect();

        let n = leaves.len();
        // where each source's columns are in the rows so far
        let mut at = vec![usize::MAX; n];
        let mut j = Model { leaves: &leaves, conds: &conds }.first();
        let mut rows = match leaves[j].made.take() { Some(r) => r, None => self.from(flat.leaves[j].0, env)? };
        at[j] = 0;
        let mut set = 1u64 << j;
        let mut width = flat.leaves[j].1;
        let local = |b: &B, at: &[usize]| { let mut b = b.clone(); remap(&mut b, &|i| at[i >> 32] + (i & LOW)); b };
        let alone: Vec<B> = conds.iter().filter(|c| c.uses & !set == 0).map(|c| local(&c.b, &at)).collect();
        if !alone.is_empty() { let mut out = vec![]; for r in rows { if self.passes(&alone, &r, env)? { out.push(r) } } rows = out }
        let straight = cols.iter().all(|c| matches!(c, Out::Col(_)));
        for k in 1..n {
            if rows.is_empty() { return Ok(Some(rows)) }
            let model = Model { leaves: &leaves, conds: &conds };
            j = model.next(set, rows.len() as f64).unwrap();
            let (seek, plain, _) = model.step(set, rows.len() as f64, j);
            let me = 1u64 << j;
            at[j] = width;
            // keys on the rows so far and on the new source, and everything else that can now be tested
            let (mut xs, mut ys, mut rest) = (vec![], vec![], vec![]);
            for c in conds.iter().filter(|c| c.uses & me != 0 && c.uses & !(set | me) == 0) {
                match (&c.edge, &c.b.k) {
                    (Some(e), BK::Cmp(_, x, y)) if e.side[0] == me || e.side[1] == me => {
                        let (x, y) = if e.side[1] == me { (x, y) } else { (y, x) };
                        xs.push(local(x, &at));
                        let mut y = (**y).clone();
                        remap(&mut y, &|i| i & LOW);
                        ys.push(y);
                    }
                    _ => rest.push(local(&c.b, &at)),
                }
            }
            // the last step writes the columns where they belong, unless something still needs the whole row
            let last: Option<Vec<usize>> = (k == n - 1 && straight && rest.is_empty()).then(|| cols.iter().map(|c| { let Out::Col(p) = c else { unreachable!() }; at[p >> 32] + (p & LOW) }).collect());
            let mut sink = if last.is_some() && flat.late.is_empty() { sink.take() } else { None };
            // the columns to write: from where, and to where
            let wide = width + flat.leaves[j].1;
            let (wide, moves): (usize, Vec<(usize, usize)>) = match &last {
                Some(c) => (c.len(), c.iter().enumerate().map(|(to, from)| (*from, to)).filter(|m| sink.as_ref().and_then(|s| s.0).is_none_or(|need| need[m.1])).collect()),
                None => (wide, (0..wide).map(|i| (i, i)).collect()),
            };
            let blank = || -> Row { (0..wide).map(|_| Value::Null).collect() };
            let mut out: Vec<Row> = vec![];
            let mut spare: Row = blank();
            let mut add = |a: &[Value], b: &[Value]| -> Res<()> {
                // a row that nobody kept is written over
                if Rc::get_mut(&mut spare).is_none() { spare = blank() }
                let row = Rc::get_mut(&mut spare).expect("just made");
                for (from, to) in &moves { row[*to] = if *from < width { a[*from].clone() } else { b[*from - width].clone() } }
                if let Some((_, g)) = &mut sink { return g(&spare) }
                if !rest.is_empty() && !self.passes(&rest, &spare, env)? { return Ok(()) }
                out.push(spare.clone());
                if out.len() > MAX_ROWS { return err("54000", format!("join passed {MAX_ROWS} rows")) }
                Ok(())
            };
            let keys = |r: &[Value], side: &[B]| -> Res<Key> { let e = Env::of(r, Some(env)); side.iter().map(|b| self.eval(b, &e)).collect::<Res<_>>().map(Key) };
            // one whole-number key on both sides, the usual case
            let lone = match (&xs[..], &ys[..]) { ([x], [y]) => x.ty.is_whole() && y.ty.is_whole(), _ => false };
            let probe = if seek < plain { self.probe(flat.leaves[j].0, &ys.iter().collect::<Vec<_>>()) } else { None };
            if let Some(p) = probe {
                for a in &rows {
                    let k = keys(a, &xs)?;
                    if k.0.iter().any(Value::is_null) { continue }
                    self.seek(&p, &k.0, env, |b| {
                        if p.keys.len() < ys.len() {
                            let e = Env::of(&b, Some(env));
                            for (k, y) in k.0.iter().zip(&ys) { let v = self.eval(y, &e)?; if v.is_null() || k.cmp(&v).is_ne() { return Ok(()) } }
                        }
                        add(a, &b)
                    })?;
                }
            } else {
                // the larger side, if it is a table, is read as it is used
                let source = flat.leaves[j].0;
                let flow = !ys.is_empty() && leaves[j].made.is_none() && leaves[j].rows > 2.0 * rows.len() as f64;
                let right = if flow { vec![] } else { match leaves[j].made.take() { Some(r) => r, None => self.from(source, env)? } };
                if ys.is_empty() {
                    for a in &rows { for b in &right { add(a, b)? } }
                } else {
                    // hash the smaller side
                    let flip = flow || rows.len() < right.len();
                    let (few, many, fk, mk) = if flip { (&rows, &right, &xs, &ys) } else { (&right, &rows, &ys, &xs) };
                    const END: u32 = u32::MAX;
                    if few.len() >= END as usize { return err("54000", format!("join passed {MAX_ROWS} rows")) }
                    // rows with one key are a list, in order: the first here, and after each the next
                    let mut next = vec![END; few.len()];
                    let mut small: HashMap<i64, u32> = HashMap::default();
                    let mut index: HashMap<Key, u32> = HashMap::default();
                    if lone { small.reserve(few.len()) } else { index.reserve(few.len()) }
                    for (i, r) in few.iter().enumerate().rev() {
                        if lone {
                            if let Some(k) = self.whole(&fk[0], &Env::of(r, Some(env)))? { if let Some(was) = small.insert(k, i as u32) { next[i] = was } }
                        } else {
                            let k = keys(r, fk)?;
                            if !k.0.iter().any(Value::is_null) { if let Some(was) = index.insert(k, i as u32) { next[i] = was } }
                        }
                    }
                    let mut look = |m: &[Value]| -> Res<()> {
                        let hit = if lone { self.whole(&mk[0], &Env::of(m, Some(env)))?.and_then(|k| small.get(&k)) } else { index.get(&keys(m, mk)?) };
                        let mut i = hit.copied().unwrap_or(END);
                        while i != END { let f = &few[i as usize]; if flip { add(f, m)? } else { add(m, f)? } i = next[i as usize] }
                        Ok(())
                    };
                    if flow { self.each(source, None, &[], env, &mut |r| look(r))? } else { for m in many { look(m)? } }
                }
            }
            rows = out;
            set |= me;
            width += flat.leaves[j].1;
            if last.is_some() { return self.late(rows, &flat.late, env).map(Some) }
        }
        // put the columns back where they were written
        let place: Vec<Out> = cols.iter().map(|c| match c { Out::Col(p) => Out::Col(at[p >> 32] + (p & LOW)), Out::Expr(b) => Out::Expr(local(b, &at)) }).collect();
        if !place.iter().enumerate().all(|(i, c)| matches!(c, Out::Col(p) if *p == i)) {
            rows = rows.iter().map(|r| { let e = Env::of(r, Some(env)); place.iter().map(|c| match c { Out::Col(p) => Ok(r[*p].clone()), Out::Expr(b) => self.eval(b, &e) }).collect::<Res<Row>>() }).collect::<Res<_>>()?;
        }
        self.late(rows, &flat.late, env).map(Some)
    }
    fn late(&self, rows: Vec<Row>, tests: &[&B], env: &Env) -> Res<Vec<Row>> {
        if tests.is_empty() { return Ok(rows) }
        let mut out = vec![];
        'rows: for r in rows { let e = Env::of(&r, Some(env)); for b in tests { if self.eval(b, &e)?.truth() != Some(true) { continue 'rows } } out.push(r) }
        Ok(out)
    }

    /// Rows that pass a table's tests, and rows read to find them.
    fn estimate(&self, t: &Table, tests: &[B], env: &Env) -> (f64, f64) {
        let n = t.rows.len() as f64;
        if tests.is_empty() { return (n, n) }
        if let Some(p) = self.path(t, tests, env) { let c = p.count() as f64; return (c, c * 2.0) }
        if let Some(f) = self.guesses.borrow().get(&(tests.as_ptr() as usize, usize::MAX)) { return (n * f, n) }
        let s = sample(t, 50);
        // an error is not this function's to report
        let hit = s.iter().filter(|r| self.passes(tests, r, env).unwrap_or(true)).count() as f64;
        let f = if s.len() == t.rows.len() { hit / n.max(1.0) } else { hit.max(0.3) / s.len() as f64 };
        self.guesses.borrow_mut().insert((tests.as_ptr() as usize, usize::MAX), f);
        (n * f, n)
    }
    /// How many different values an expression has, and whether an index starts with it.
    fn values(&self, leaves: &[Leaf], b: &B) -> (f64, bool) {
        let all: f64 = leaves.iter().enumerate().filter(|(i, _)| uses(b) >> i & 1 == 1).map(|(_, l)| l.base).product();
        let Some(p) = column(b) else { return ((all / 10.0).max(1.0), false) };
        let (leaf, c) = (&leaves[p >> 32], p & LOW);
        let Some(t) = leaf.table else {
            let r = leaf.made.as_ref().unwrap();
            let step = (r.len() / 100).max(1);
            return (count(all, r.iter().step_by(step).map(|r| &r[c])), false)
        };
        // the row id of a table being changed
        if c == t.cols.len() { return (all, false) }
        let mut ixs = t.uniques.iter().chain(&t.indexes).filter(|i| i.cols.first() == Some(&c));
        let ix = ixs.clone().find(|i| i.cols.len() == 1).or_else(|| ixs.next());
        if t.uniques.iter().any(|u| u.cols == [c]) { return (all.max(1.0), true) }
        let key = (t as *const Table as usize, c);
        if let Some(v) = self.guesses.borrow().get(&key) { return (*v, ix.is_some()) }
        let v = match ix {
            // a row whose key has k rows stands for 1/k of a value
            Some(ix) => {
                let n = ix.tree.len();
                let s = n.min(12);
                let each = (0..s).filter_map(|i| ix.tree.range(i * n / s, n).next()).map(|x| { let (a, b) = ix.span(&[x.0[c].clone()], &None, &None); 1.0 / (b - a).max(1) as f64 });
                (each.sum::<f64>() / s.max(1) as f64 * n as f64).max(1.0)
            }
            None => count(all, sample(t, 100).iter().map(|r| &r[c])),
        };
        self.guesses.borrow_mut().insert(key, v);
        (v, ix.is_some())
    }
}
/// Evenly spaced rows.
fn sample(t: &Table, s: usize) -> Vec<&Row> { let n = t.rows.len(); let s = s.min(n); (0..s).filter_map(|i| t.rows.range(i * n / s, n).next()).map(|x| &x.0).collect() }
fn count<'v>(n: f64, v: impl Iterator<Item = &'v Value>) -> f64 {
    let mut seen: HashMap<Key, usize> = HashMap::default();
    let mut s = 0;
    for v in v { s += 1; *seen.entry(Key(vec![v.clone()])).or_default() += 1 }
    distinct(n, s as f64, seen.len() as f64, seen.values().filter(|c| **c == 1).count() as f64).max(1.0)
}
