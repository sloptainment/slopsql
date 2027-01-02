//! Grouping and aggregates over whole pages of a table or an index at a time, for columns that
//! hold whole numbers. A page with anything else in it goes row by row, as do other queries.
use super::exec::*;
use super::func::{Acc, Agg};
use super::plan::*;
use super::value::*;
use super::*;
use crate::sqlite::{body, layout, Cell::*, Node};

/// A group: its key, its aggregates, arguments put off for sorting, and columns of the row that stands for it.
pub struct One { pub key: Vec<Cell>, pub accs: Vec<Acc>, pub late: Vec<Vec<(Vec<Cell>, Vec<Cell>)>>, pub saved: Vec<Cell> }
/// Where a value is in a record: a column, or the row id.
#[derive(Clone, Copy, PartialEq)]
enum At { Col(usize), Id }
/// Where a register of a source is in its records.
fn place(l: &Level, t: &schema::Table, index: Option<usize>, x: &X) -> Option<At> {
    let X::Reg(r) = x else { return None };
    let c = r.checked_sub(l.base).filter(|c| *c <= l.width)?;
    if c == l.width || Some(c) == t.alias { return Some(index.map_or(At::Id, At::Col)) }
    if t.cols[c].aff == Aff::Real { return None }
    l.slots.iter().position(|s| s.0 == c).map(At::Col)
}
/// For ORDER BY with a LIMIT: rows that come after the last one that is still wanted need no more than a look.
pub struct Bar { pub level: usize, at: At, desc: bool, pub last: Option<i64>, cols: [Vec<i64>; 1], ids: Vec<i64> }
impl Bar {
    pub fn plan(c: &Core_, x: usize, desc: bool) -> Option<Bar> {
        let [l] = &c.levels[..] else { return None };
        let Source::Table(t) = &l.src else { return None };
        if t.clustered.is_some() || l.left || l.right || c.group.is_some() || !c.wins.is_empty() || c.distinct || !l.on.is_empty() || !l.tests.is_empty() || !matches!(l.access, Access::Scan(false) | Access::RowidRange(_, _, false)) { return None }
        if !c.out.iter().chain(&c.extra).all(|x| matches!(x, X::Reg(_) | X::Lit(_))) { return None }
        Some(Bar { level: l.id, at: place(l, t, None, c.out.iter().chain(&c.extra).nth(x)?)?, desc, last: None, cols: [vec![]], ids: vec![] })
    }
    /// Reads the column out of a page. `false`: it does not only hold whole numbers.
    pub fn read(&mut self, n: &Node, a: usize, b: usize) -> Res<bool> {
        self.cols[0].clear();
        self.ids.clear();
        Ok(match self.at { At::Id => n.pull(a..b, &[], &mut [], Some(&mut self.ids))?, At::Col(c) => n.pull(a..b, &[c], &mut self.cols, None)? })
    }
    /// The next place from `k` on that may matter.
    #[inline]
    pub fn next(&self, k: usize) -> usize {
        let v = if self.at == At::Id { &self.ids } else { &self.cols[0] };
        let Some(w) = self.last else { return k };
        k + if self.desc { v[k..].iter().position(|x| *x >= w) } else { v[k..].iter().position(|x| *x <= w) }.unwrap_or(v.len() - k)
    }
}
/// How the pages are to be read.
struct Spec { level: usize, /** whole numbers to compare with, and which of `want` they are for */ tests: Option<Vec<(Op, usize)>>, /** columns in the order they are in */ want: Vec<usize>, key: Option<At>, /** for each aggregate */ args: Vec<Option<At>>, keep: usize, kinds: Vec<Agg> }
/// The groups so far.
#[derive(Default)]
pub struct Groups { pub all: Vec<One>, pub index: HashMap<Vec<u8>, usize>, pub ints: Map<u64, usize>, /** the same for small keys: one more than their place */ near: Vec<u32>, spec: Option<Spec>, cols: Vec<Vec<i64>>, ids: Vec<i64>, picked: Vec<u32>, lay: Vec<(u64, u32)>, open: Vec<u32> }

impl Groups {
    pub fn fresh(g: &Group, c: &Core_, key: Vec<Cell>) -> One { One { key, accs: g.aggs.iter().map(|a| Acc::new(a.kind, a.distinct)).collect(), late: vec![vec![]; g.aggs.len()], saved: vec![Null; c.keep.len()] } }
    /// Can this query go by pages?
    pub fn plan(&mut self, c: &Core_, g: &Group) {
        let [l] = &c.levels[..] else { return };
        let Source::Table(t) = &l.src else { return };
        if t.clustered.is_some() || l.left || l.right || !l.on.is_empty() || !l.tests.is_empty() || !l.made.is_empty() || g.first || g.keys.len() > 1 { return }
        let index = if let Access::Index { ix, covers, .. } = &l.access { if !covers { return } Some(ix.cols.len() - 1) } else if matches!(l.access, Access::Scan(false) | Access::RowidRange(_, _, false)) { None } else { return };
        let at = |x: &X| place(l, t, index, x);
        let key = match g.keys.first() { Some(k) => match at(k) { Some(k) => Some(k), None => return }, None => None };
        // only the key itself may be wanted from the rows
        if !c.keep.iter().all(|r| at(&X::Reg(*r)).is_some_and(|a| Some(a) == key)) { return }
        let mut args = vec![];
        for a in &g.aggs {
            if a.distinct || a.filter.is_some() || !a.order.is_empty() || !matches!(a.kind, Agg::Count | Agg::Sum | Agg::Total | Agg::Avg | Agg::Min | Agg::Max) { return }
            args.push(match &a.args[..] { [] => None, [x] => match at(x) { Some(x) => Some(x), None => return }, _ => return });
        }
        let whole = l.quick.iter().all(|q| q.op.is_some());
        let mut want: Vec<usize> = args.iter().flatten().chain(&key).filter_map(|a| if let At::Col(c) = a { Some(*c) } else { None }).chain(l.quick.iter().filter(|_| whole).map(|q| q.at)).collect();
        want.sort_unstable();
        want.dedup();
        let tests = whole.then(|| l.quick.iter().map(|q| (q.op.expect("checked"), want.binary_search(&q.at).expect("listed"))).collect());
        self.cols = vec![vec![]; want.len()];
        self.spec = Some(Spec { level: l.id, tests, want, key, args, keep: c.keep.len(), kinds: g.aggs.iter().map(|a| a.kind).collect() });
    }
    pub fn for_level(&self, l: &Level) -> bool { self.spec.as_ref().is_some_and(|s| s.level == l.id) }
    /// Takes the rows or keys from `a` to `b` of a page. `false` if they have to go one by one.
    pub fn eat(&mut self, l: &Level, with: &[Cell], case: bool, n: &Node, a: usize, b: usize) -> Res<bool> {
        let Some(s) = &self.spec else { return Ok(false) };
        if !n.is_leaf() || b - a < 4 { return Ok(false) }
        for c in &mut self.cols { c.clear() }
        self.ids.clear();
        let mut count = b - a;
        let whole = s.tests.as_ref().filter(|_| with.iter().all(|w| matches!(w, Int(_))));
        let ids = s.key == Some(At::Id) || s.args.contains(&Some(At::Id));
        if let Some(tests) = whole {
            if !(s.want.is_empty() && !ids || n.pull(a..b, &s.want, &mut self.cols, ids.then_some(&mut self.ids))?) { return Ok(false) }
            if !tests.is_empty() {
                // which rows pass, then only those
                self.picked.clear();
                self.picked.resize(count, 0);
                let mut k = 0;
                for (t, ((op, at), w)) in tests.iter().zip(with).enumerate() {
                    let Int(w) = w else { return Ok(false) };
                    let c = &self.cols[*at][..];
                    macro_rules! pick { ($f:expr) => { if t == 0 { for (i, v) in c.iter().enumerate() { self.picked[k] = i as u32; k += $f(v, w) as usize } } else { let m = k; k = 0; for j in 0..m { let i = self.picked[j]; self.picked[k] = i; k += $f(&c[i as usize], w) as usize } } } }
                    match op { Op::Eq | Op::Is => pick!(i64::eq), Op::Ne | Op::IsNot => pick!(i64::ne), Op::Lt => pick!(i64::lt), Op::Le => pick!(i64::le), Op::Gt => pick!(i64::gt), _ => pick!(i64::ge) }
                }
                self.picked.truncate(k);
                count = k;
                for c in self.cols.iter_mut().chain(ids.then_some(&mut self.ids)) { for (j, i) in self.picked.iter().enumerate() { c[j] = c[*i as usize] } c.truncate(k) }
            }
        } else {
            let most = l.quick.iter().map(|q| q.at + 1).max().unwrap_or(0);
            self.lay.resize(most, (0, 0));
            self.picked.clear();
            self.open.clear();
            let word = match (&l.quick[..], with) { ([q], [Text(w)]) if q.op.is_none() && !case => word_of(w), _ => None };
            for i in a..b {
                let Some(d) = n.here(i)? else { return Ok(false) };
                let k = layout(d, &mut self.lay)?;
                if let Some(w) = &word {
                    let Some(at) = self.lay.get(l.quick[0].at).filter(|_| k == most) else { return Ok(false) };
                    if at.0 >= 13 && at.0 & 1 == 1 { if has_word(until_nul(body(d, *at)), w) { self.picked.push(i as u32) } continue }
                }
                if Run::passes(l, with, case, d, &self.lay[..k], &mut self.open) { self.picked.push(i as u32) }
                if !self.open.is_empty() { return Ok(false) }
            }
            count = self.picked.len();
            if !(s.want.is_empty() && !ids) && !n.pull(self.picked.iter().map(|i| *i as usize), &s.want, &mut self.cols, ids.then_some(&mut self.ids))? { return Ok(false) }
        }
        if count == 0 { return Ok(true) }
        let (cols, ids) = (&self.cols, &self.ids);
        let get = |a: At| -> &[i64] { match a { At::Id => &ids[..count], At::Col(c) => &cols[s.want.binary_search(&c).expect("listed")][..count] } };
        let Some(key) = s.key else {
            for (x, a) in self.all[0].accs.iter_mut().zip(&s.args) { match a { None => x.ticks(count as i64), Some(a) => x.whole(get(*a)) } }
            return Ok(true);
        };
        let keys = get(key);
        // the place of each row's group
        let (near, ints, all) = (&mut self.near, &mut self.ints, &mut self.all);
        self.picked.clear();
        for k in keys {
            let small = (*k as u64) < 1 << 16;
            if small { if let Some(p) = near.get(*k as usize) { if *p > 0 { self.picked.push(p - 1); continue } } }
            let p = *ints.entry(*k as u64).or_insert(all.len());
            if p == all.len() { all.push(One { key: vec![Int(*k)], accs: s.kinds.iter().map(|k| Acc::new(*k, false)).collect(), late: vec![vec![]; s.kinds.len()], saved: vec![Int(*k); s.keep] }) }
            if small { if near.len() <= *k as usize { near.resize((*k as usize + 1).next_power_of_two(), 0) } near[*k as usize] = p as u32 + 1 }
            self.picked.push(p as u32);
        }
        for (x, a) in s.args.iter().enumerate() {
            match a {
                None => for p in &self.picked { all[*p as usize].accs[x].tick() },
                Some(a) => for (p, v) in self.picked.iter().zip(get(*a)) { let o = &mut all[*p as usize]; if o.accs[x].integer(*v) { for (s, k) in o.saved.iter_mut().zip(std::iter::repeat(&o.key[0])) { if matches!(s, Real(_)) { *s = k.clone() } } } },
            }
        }
        Ok(true)
    }
}
