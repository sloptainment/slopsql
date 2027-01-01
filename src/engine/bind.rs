//! Resolves names against the catalog, assigns types, and plans. This is also the type checker:
//! `slopsql check --catalog` runs it without executing anything.
use super::ast::*;
use super::func;
use super::plans::{Slot, Slots, Step};
use super::value::*;
use super::Db;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub struct B { pub ty: Type, pub k: BK }

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Src { Row, Agg, Win }

#[derive(Clone, Debug, PartialEq)]
pub enum BK {
    Const(Value),
    /// a literal or `?` of a plan that is run more than once
    Param(usize, Rc<Slots>),
    /// how many queries out, which part of that query's row, and where in it
    Ref(usize, Src, usize),
    And(Box<B>, Box<B>), Or(Box<B>, Box<B>), Not(Box<B>), Neg(Box<B>),
    Cmp(Op, Box<B>, Box<B>), Arith(Op, Box<B>, Box<B>),
    IsNull(Box<B>), IsTruth(Box<B>, Option<bool>), Distinct(Box<B>, Box<B>),
    In(Box<B>, Vec<B>),
    Case(Vec<(B, B)>, Option<Box<B>>),
    Cast(Box<B>, Cast),
    Func(&'static str, Vec<B>),
    Extreme(bool, Vec<B>),
    Sub(Sub),
}
impl PartialEq for Value { fn eq(&self, o: &Value) -> bool { Key(vec![self.clone()]) == Key(vec![o.clone()]) } }

#[derive(Clone, Debug)]
pub struct Sub { pub id: usize, pub plan: Rc<Plan>, pub kind: SubKind, pub lhs: Vec<B>, pub cached: bool }
impl PartialEq for Sub {
    fn eq(&self, o: &Sub) -> bool { self.id == o.id || (self.kind == o.kind && self.lhs == o.lhs && self.shape() == o.shape()) }
}
impl Sub {
    /// The plan with subquery ids blanked, to recognize the same subquery written twice.
    fn shape(&self) -> String {
        let s = format!("{:?}", self.plan);
        let mut p = s.split("Sub { id: ");
        let first = p.next().unwrap_or_default().to_string();
        p.fold(first, |a, x| a + "Sub { " + x.trim_start_matches(|c: char| c.is_ascii_digit()))
    }
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum SubKind { Scalar, Exists, Quant(Op, bool) }

pub type SortKey = (B, bool, bool); // expression, descending, nulls first

#[derive(Clone, Debug)]
pub struct Plan {
    pub cols: Vec<(String, Type)>, pub ctes: Vec<CtePlan>, pub body: Node, pub sort: Vec<SortKey>, pub distinct_on: Vec<B>,
    pub limit: Option<B>, pub offset: Option<B>, pub ties: bool,
}
#[derive(Clone, Debug)]
pub struct CtePlan { pub id: usize, pub plan: Plan, pub step: Option<(Plan, bool)> }
#[derive(Clone, Debug)]
pub enum Node { Select(Box<SelectPlan>), Values(Vec<Vec<B>>), Set(SetOp, bool, Box<Plan>, Box<Plan>), Nested(Box<Plan>), Rows(FromPlan) }
#[derive(Clone, Debug)]
pub struct SelectPlan { pub from: FromPlan, pub filter: Option<B>, pub group: Option<GroupPlan>, pub having: Option<B>, pub wins: Vec<WinPlan>, pub proj: Vec<B>, pub distinct: bool }
#[derive(Clone, Debug)]
pub struct GroupPlan { pub keys: Vec<B>, pub sets: Vec<Vec<usize>>, pub aggs: Vec<AggPlan> }
#[derive(Clone, Debug, PartialEq)]
pub struct AggPlan { pub name: &'static str, pub args: Vec<B>, pub distinct: bool, pub filter: Option<B>, pub order: Vec<SortKey>, pub ty: Type, pub grouping: Vec<usize> }
#[derive(Clone, Debug, PartialEq)]
pub enum BoundPlan { Start, Preceding(B), Current, Following(B), End }
#[derive(Clone, Debug, PartialEq)]
pub struct WinPlan { pub func: &'static str, pub args: Vec<B>, pub agg: Option<AggPlan>, pub partition: Vec<B>, pub order: Vec<SortKey>, pub unit: Unit, pub from: BoundPlan, pub to: BoundPlan, pub exclude: Exclude }
#[derive(Clone, Debug)]
pub enum FromPlan {
    One,
    /// a table, with its row ids as a last column if `ids`, keeping the rows that pass every test
    Scan { table: String, ids: bool, tests: Vec<B> },
    Cte(usize), Query(Box<Plan>), Series(Vec<B>),
    Join { l: Box<FromPlan>, r: Box<FromPlan>, kind: JoinKind, lateral: bool, eq: Vec<(B, B)>, rest: Option<B>, lw: usize, rw: usize },
    /// appends computed columns
    Map(Box<FromPlan>, Vec<B>),
}

#[derive(Clone, Debug)]
pub struct Col { pub table: Option<String>, pub name: String, pub ty: Type, pub merged: bool, pub base: Option<(String, usize)> }
#[derive(Clone, Debug, Default)]
pub struct Scope { pub cols: Vec<Col>, pub star: Vec<usize> }
impl Scope {
    fn push(&mut self, c: Col) { self.star.push(self.cols.len()); self.cols.push(c) }
    fn join(mut self, r: Scope) -> Scope { let n = self.cols.len(); self.cols.extend(r.cols); self.star.extend(r.star.iter().map(|i| i + n)); self }
}

struct AggState { keys: Vec<B>, aggs: Vec<AggPlan>, inside: bool }
struct FrameState { scope: Scope, agg: Option<AggState>, wins: Option<Vec<WinPlan>>, windows: Vec<(String, Window)>, no_agg: &'static str }
struct CteInfo { name: String, id: usize, cols: Vec<(String, Type)>, volatile: bool }

pub struct Binder<'a> { db: &'a Db, frames: Vec<FrameState>, ctes: Vec<CteInfo>, next: usize, low: usize, volatile: bool,
    /// column types an INSERT expects from its query, for literals with no type of their own
    pub want: Option<Vec<Type>>,
    /// where literals and `?` become parameters
    pub slots: Option<Rc<Slots>> }

fn konst(v: Value, ty: Type) -> B { B { ty, k: BK::Const(v) } }
fn at<T>(p: usize, r: Res<T>) -> Res<T> { r.map_err(|e| e.at(p)) }
fn bx(b: B) -> Box<B> { Box::new(b) }

pub fn coerce(b: B, to: Type, how: Cast) -> Res<B> {
    if b.ty == to { return Ok(b) }
    if !can_cast(b.ty, to, how) { return err("42804", format!("expected {to} but found {}", b.ty)) }
    if let BK::Param(i, s) = &b.k {
        // an untyped literal is read as text
        let from = if b.ty == Type::Unknown { Type::Text } else { b.ty };
        return Ok(B { ty: to, k: BK::Param(s.then(*i, Step::Cast(from, to, how)), s.clone()) });
    }
    if let BK::Const(v) = &b.k { return Ok(konst(cast(v.clone(), if b.ty == Type::Unknown { Type::Text } else { b.ty }, to, how)?, to)) }
    let from_unknown = b.ty == Type::Unknown;
    Ok(B { ty: to, k: BK::Cast(bx(if from_unknown { B { ty: Type::Text, ..b } } else { b }), how) })
}
fn settle(b: B) -> Res<B> { if b.ty == Type::Unknown { coerce(b, Type::Text, Cast::Implicit) } else { Ok(b) } }
fn unify(items: Vec<B>, what: &str) -> Res<(Vec<B>, Type)> {
    let mut t = Type::Unknown;
    for i in &items { t = t.common(i.ty).map_or_else(|| err("42804", format!("{what} types {t} and {} cannot be matched", i.ty)), Ok)? }
    if t == Type::Unknown { t = Type::Text }
    Ok((items.into_iter().map(|b| coerce(b, t, Cast::Implicit)).collect::<Res<_>>()?, t))
}

/// Visits every node outside subqueries; returns false if there was a subquery.
pub fn walk(b: &B, f: &mut dyn FnMut(&B)) -> bool {
    f(b);
    let mut v: Vec<&B> = vec![];
    match &b.k {
        BK::Const(_) | BK::Param(..) | BK::Ref(..) => {}
        BK::And(a, c) | BK::Or(a, c) | BK::Cmp(_, a, c) | BK::Arith(_, a, c) | BK::Distinct(a, c) => v.extend([&**a, &**c]),
        BK::Not(a) | BK::Neg(a) | BK::IsNull(a) | BK::IsTruth(a, _) | BK::Cast(a, _) => v.push(a),
        BK::In(a, l) => { v.push(a); v.extend(l) }
        BK::Case(w, e) => { for (a, c) in w { v.extend([a, c]) } v.extend(e.as_deref()) }
        BK::Func(_, a) | BK::Extreme(_, a) => v.extend(a),
        BK::Sub(_) => return false,
    }
    v.into_iter().fold(true, |ok, x| walk(x, f) && ok)
}
/// Calls `f` on every reference to the current row, which it may replace.
pub fn refs(b: &mut B, f: &mut dyn FnMut(&mut B)) {
    match &mut b.k {
        BK::Ref(0, Src::Row, _) => f(b),
        BK::Const(_) | BK::Param(..) | BK::Ref(..) | BK::Sub(_) => {}
        BK::And(a, c) | BK::Or(a, c) | BK::Cmp(_, a, c) | BK::Arith(_, a, c) | BK::Distinct(a, c) => { refs(a, f); refs(c, f) }
        BK::Not(a) | BK::Neg(a) | BK::IsNull(a) | BK::IsTruth(a, _) | BK::Cast(a, _) => refs(a, f),
        BK::In(a, l) => { refs(a, f); l.iter_mut().for_each(|x| refs(x, f)) }
        BK::Case(w, e) => { for (a, c) in w { refs(a, f); refs(c, f) } if let Some(e) = e { refs(e, f) } }
        BK::Func(_, a) | BK::Extreme(_, a) => a.iter_mut().for_each(|x| refs(x, f)),
    }
}
/// Renumbers references to the current row.
pub fn remap(b: &mut B, f: &dyn Fn(usize) -> usize) { refs(b, &mut |x| if let BK::Ref(0, Src::Row, i) = &mut x.k { *i = f(*i) }) }
fn conjuncts(b: B, out: &mut Vec<B>) { match b.k { BK::And(a, c) => { conjuncts(*a, out); conjuncts(*c, out) } _ => out.push(b) } }
fn and_all(v: Vec<B>) -> Option<B> { v.into_iter().reduce(|a, b| B { ty: Type::Bool, k: BK::And(bx(a), bx(b)) }) }
/// (lowest, highest) column used, or `None` if it cannot be moved.
fn span(b: &B) -> Option<(usize, usize)> {
    let (mut lo, mut hi, mut ok) = (usize::MAX, 0, true);
    ok &= walk(b, &mut |x| match x.k { BK::Ref(0, Src::Row, i) => { lo = lo.min(i); hi = hi.max(i) } BK::Ref(0, ..) => lo = 0, _ => {} });
    ok.then_some((lo, hi))
}

impl FromPlan {
    /// Moves a WHERE condition down to the innermost place that has all its columns.
    fn push(&mut self, c: B) -> Option<B> {
        match self {
            FromPlan::Scan { tests, .. } => if self_contained(&c) { tests.push(c); None } else { Some(c) },
            FromPlan::Map(f, _) => {
                let FromPlan::Join { lw, rw, .. } = &**f else { return Some(c) };
                if span(&c).is_some_and(|s| s.0 != usize::MAX && s.1 < lw + rw) { f.push(c) } else { Some(c) }
            }
            FromPlan::Join { l, r, kind, lateral, eq, rest, lw, rw } => {
                let Some((lo, hi)) = span(&c).filter(|s| s.0 != usize::MAX && s.1 < *lw + *rw) else { return Some(c) };
                if hi < *lw && matches!(kind, JoinKind::Inner | JoinKind::Left) {
                    let c = l.push(c)?;
                    if *kind == JoinKind::Left { return Some(c) }
                    add_join_cond(c, *lw, eq, rest);
                    return None;
                }
                if *kind != JoinKind::Inner { return Some(c) }
                if let Some(c) = push_right(r, *lateral, *lw, lo, c) { add_join_cond(c, *lw, eq, rest) }
                None
            }
            _ => Some(c),
        }
    }
}
fn push_right(r: &mut FromPlan, lateral: bool, lw: usize, lo: usize, mut c: B) -> Option<B> {
    if lo < lw || lateral { return Some(c) }
    remap(&mut c, &|i| i - lw);
    let mut c = r.push(c)?;
    remap(&mut c, &|i| i + lw);
    Some(c)
}
/// Can this be evaluated knowing one table's row (and the enclosing queries')?
pub fn self_contained(b: &B) -> bool { let mut ok = true; walk(b, &mut |x| if let BK::Sub(s) = &x.k { ok &= s.cached && s.lhs.is_empty() }); ok }
fn add_join_cond(c: B, lw: usize, eq: &mut Vec<(B, B)>, rest: &mut Option<B>) {
    if let BK::Cmp(Op::Eq, a, b) = &c.k {
        if let (Some((al, ah)), Some((bl, bh))) = (span(a), span(b)) {
            if al != usize::MAX && bl != usize::MAX {
                let sides = if ah < lw && bl >= lw { Some((a, b)) } else if bh < lw && al >= lw { Some((b, a)) } else { None };
                if let Some((l, r)) = sides { let mut r = (**r).clone(); remap(&mut r, &|i| i - lw); eq.push(((**l).clone(), r)); return }
            }
        }
    }
    *rest = and_all(rest.take().into_iter().chain([c]).collect());
}

fn children(e: &Expr) -> Vec<&Expr> {
    use ExprKind::*;
    match &e.kind {
        Lit(..) | Arg(_) | Column(_) | Default | Exists(_) | Scalar(_) => vec![],
        Row(v) | Call(_, v) | Grouping(v) => v.iter().collect(),
        Neg(a) | Not(a) | IsNull(a) | IsTruth(a, _) | Cast(a, _) | Quantified(a, ..) => vec![a],
        And(a, b) | Or(a, b) | Bin(_, a, b) | Distinct(a, b) => vec![a, b],
        InList(a, v) => std::iter::once(&**a).chain(v).collect(),
        Case(w, e) => w.iter().flat_map(|(a, b)| [a, b]).chain(e.as_deref()).collect(),
        Agg(a) => a.args.iter().collect(),
        Window(f, w) => children(f).into_iter().chain(&w.partition).chain(w.order.iter().map(|o| &o.expr)).collect(),
    }
}
fn has_agg(e: &Expr) -> bool { matches!(e.kind, ExprKind::Agg(_) | ExprKind::Grouping(_)) || children(e).into_iter().any(has_agg) }
fn label(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Column(c) => c.last().unwrap().clone(),
        ExprKind::Cast(e, _) => label(e),
        ExprKind::Call(n, _) => n.clone(),
        ExprKind::Agg(a) => a.name.clone(),
        ExprKind::Window(f, _) => label(f),
        ExprKind::Case(..) => "CASE".into(),
        ExprKind::Exists(_) => "EXISTS".into(),
        ExprKind::Grouping(_) => "GROUPING".into(),
        ExprKind::Scalar(q) => match &q.body { Body::Select(s) => match s.items.first() { Some(Item::Expr(_, Some(a))) => a.clone(), Some(Item::Expr(e, None)) => label(e), _ => "?column?".into() }, _ => "?column?".into() },
        _ => "?column?".into(),
    }
}

impl<'a> Binder<'a> {
    pub fn new(db: &'a Db) -> Self { Binder { db, frames: vec![], ctes: vec![], next: 0, low: usize::MAX, volatile: false, want: None, slots: None } }
    fn id(&mut self) -> usize { self.next += 1; self.next }
    pub fn push_scope(&mut self, scope: Scope) { self.frames.push(FrameState { scope, agg: None, wins: None, windows: vec![], no_agg: "here" }) }
    pub fn pop_scope(&mut self) -> Scope { self.frames.pop().unwrap().scope }

    pub fn table_scope(&self, name: &str, alias: Option<&str>) -> Res<Scope> {
        let Some(t) = self.db.tables.get(name) else { return self.unknown_table(name) };
        let mut s = Scope::default();
        for (i, c) in t.cols.iter().enumerate() { s.push(Col { table: Some(alias.unwrap_or(name).into()), name: c.name.clone(), ty: c.ty, merged: false, base: Some((name.into(), i)) }) }
        Ok(s)
    }
    fn unknown_table<T>(&self, name: &str) -> Res<T> { err("42P01", format!("table {name} does not exist")) }

    // ---- queries ----

    pub fn query(&mut self, q: &Query) -> Res<Plan> {
        let depth = self.ctes.len();
        let r = self.query_in(q);
        self.ctes.truncate(depth);
        r
    }
    pub fn with(&mut self, ctes: &[Cte], recursive: bool) -> Res<Vec<CtePlan>> {
        let mut out = vec![];
        for c in ctes {
            let id = self.id();
            let refers = recursive && mentions(&c.query, &c.name);
            let named = |cols: Vec<(String, Type)>| -> Res<Vec<(String, Type)>> {
                if c.cols.len() > cols.len() { return err("42P10", format!("WITH query {} has {} columns but {} names", c.name, cols.len(), c.cols.len())) }
                Ok(cols.into_iter().enumerate().map(|(i, (n, t))| (c.cols.get(i).cloned().unwrap_or(n), t)).collect())
            };
            let outer_vol = std::mem::replace(&mut self.volatile, false);
            let outer_low = std::mem::replace(&mut self.low, usize::MAX);
            let base = self.frames.len();
            let info = |cols, volatile| CteInfo { name: c.name.clone(), id, cols, volatile };
            if refers {
                let Body::Set(SetOp::Union, all, l, r) = &c.query.body else { return err("42P19", format!("recursive query {} must be: non-recursive term UNION [ALL] recursive term", c.name)) };
                if !c.query.order.is_empty() || c.query.limit.is_some() || c.query.offset.is_some() { return unsupported("ORDER BY or LIMIT in a recursive query") }
                let plan = self.query(l)?;
                let cols = named(plan.cols.clone())?;
                self.ctes.push(info(cols.clone(), true));
                let mut step = self.query(r)?;
                self.ctes.pop();
                if step.cols.len() != cols.len() { return err("42601", "each side of UNION must have the same number of columns") }
                for (i, (a, b)) in cols.iter().zip(&step.cols).enumerate() {
                    if a.1.common(b.1) != Some(a.1) { return err("42804", format!("recursive query {} column {} has type {} in the non-recursive term but {} overall", c.name, i + 1, a.1, b.1)) }
                }
                step = recast(step, &cols.iter().map(|c| c.1).collect::<Vec<_>>())?;
                let vol = self.low < base;
                self.ctes.push(info(cols, vol));
                out.push(CtePlan { id, plan, step: Some((step, *all)) });
            } else {
                let plan = self.query(&c.query)?;
                let cols = named(plan.cols.clone())?;
                let vol = self.volatile || self.low < base;
                self.ctes.push(info(cols, vol));
                out.push(CtePlan { id, plan, step: None });
            }
            self.volatile |= outer_vol;
            self.low = self.low.min(outer_low);
        }
        Ok(out)
    }
    fn query_in(&mut self, q: &Query) -> Res<Plan> {
        let want = self.want.take();
        let ctes = self.with(&q.with, q.recursive)?;
        let mut p = match &q.body {
            Body::Select(s) => self.select(s, &q.order, want)?,
            Body::Nested(n) if q.order.is_empty() && q.limit.is_none() && q.offset.is_none() => { self.want = want; self.query(n)? }
            b => {
                let mut p = self.body(b)?;
                let mut s = Scope::default();
                for (n, t) in &p.cols { s.push(Col { table: None, name: n.clone(), ty: *t, merged: false, base: None }) }
                self.push_scope(s);
                let sort = q.order.iter().map(|o| {
                    let b = match &o.expr.kind { ExprKind::Lit(Value::Int(i), _) => self.ordinal(*i, &p.cols, o.expr.pos)?, _ => self.expr(&o.expr)? };
                    Ok((settle(b)?, o.desc, o.nulls_first.unwrap_or(o.desc)))
                }).collect::<Res<_>>();
                self.pop_scope();
                p.sort = sort?;
                p
            }
        };
        if !ctes.is_empty() { if !p.ctes.is_empty() { p = nest(p) } p.ctes = ctes }
        if q.limit.is_some() || q.offset.is_some() {
            if p.limit.is_some() || p.offset.is_some() { let c = std::mem::take(&mut p.ctes); p = nest(p); p.ctes = c }
            // LIMIT and OFFSET cannot see the query's own columns
            let count = |s: &mut Self, e: &Option<Expr>| e.as_ref().map(|e| { let b = s.expr(e)?; at(e.pos, coerce(b, Type::BigInt, Cast::Assignment)) }).transpose();
            p.limit = count(self, &q.limit)?;
            p.offset = count(self, &q.offset)?;
            p.ties = q.ties;
            if q.ties && p.sort.is_empty() { return err("42601", "WITH TIES needs an ORDER BY") }
        }
        Ok(p)
    }
    fn ordinal(&self, i: i64, cols: &[(String, Type)], pos: usize) -> Res<B> {
        if i < 1 || i as usize > cols.len() { return at(pos, err("42P10", format!("position {i} is not in the select list"))) }
        Ok(B { ty: cols[i as usize - 1].1, k: BK::Ref(0, Src::Row, i as usize - 1) })
    }
    fn body(&mut self, b: &Body) -> Res<Plan> {
        let simple = |cols, body| Plan { cols, ctes: vec![], body, sort: vec![], distinct_on: vec![], limit: None, offset: None, ties: false };
        Ok(match b {
            Body::Select(s) => self.select(s, &[], None)?,
            Body::Nested(q) => { let p = self.query(q)?; simple(p.cols.clone(), Node::Nested(Box::new(p))) }
            Body::Table(n, pos) => { let (f, s) = at(*pos, self.named(n, &Alias::default()))?; simple(s.cols.into_iter().map(|c| (c.name, c.ty)).collect(), Node::Rows(f)) }
            Body::Values(rows) => {
                let n = rows[0].len();
                let mut b: Vec<Vec<B>> = vec![vec![]; n];
                for r in rows {
                    if r.len() != n { return at(r[0].pos, err("42601", "VALUES rows must all have the same length")) }
                    for (c, e) in b.iter_mut().zip(r) { c.push(self.expr(e)?) }
                }
                let mut cols = vec![];
                let mut u = vec![];
                for (i, c) in b.into_iter().enumerate() { let (v, t) = unify(c, "VALUES")?; cols.push((format!("COLUMN{}", i + 1), t)); u.push(v.into_iter()) }
                let rows = (0..rows.len()).map(|_| u.iter_mut().map(|c| c.next().unwrap()).collect()).collect();
                simple(cols, Node::Values(rows))
            }
            Body::Set(op, all, l, r) => {
                let (mut l, mut r) = (self.query(l)?, self.query(r)?);
                if l.cols.len() != r.cols.len() { return err("42601", format!("set operation on {} and {} columns", l.cols.len(), r.cols.len())) }
                let types: Vec<Type> = l.cols.iter().zip(&r.cols).map(|(a, b)| a.1.common(b.1).map_or_else(|| err("42804", format!("set operation types {} and {} cannot be matched", a.1, b.1)), Ok)).collect::<Res<_>>()?;
                l = recast(l, &types)?;
                r = recast(r, &types)?;
                let cols = l.cols.iter().map(|c| c.0.clone()).zip(types).collect();
                simple(cols, Node::Set(*op, *all, Box::new(l), Box::new(r)))
            }
        })
    }

    fn select(&mut self, s: &Select, order: &[Order], want: Option<Vec<Type>>) -> Res<Plan> {
        let (mut from, scope) = self.from_list(&s.from)?;
        self.push_scope(scope);
        let r = self.select_in(s, order, &mut from, &want.unwrap_or_default());
        self.frames.pop();
        r
    }
    fn top(&mut self) -> &mut FrameState { self.frames.last_mut().unwrap() }

    fn select_in(&mut self, s: &Select, order: &[Order], from: &mut FromPlan, want: &[Type]) -> Res<Plan> {
        self.top().no_agg = "in WHERE";
        let mut filter = None;
        if let Some(f) = &s.filter {
            let mut c = vec![];
            conjuncts(self.bool(f)?, &mut c);
            filter = and_all(c.into_iter().filter_map(|c| from.push(c)).collect());
        }
        self.top().windows = s.windows.clone();
        // expand the select list
        enum It<'x> { Col(usize), Expr(&'x Expr) }
        let mut items: Vec<(It, String)> = vec![];
        for i in &s.items {
            match i {
                Item::Expr(e, a) => items.push((It::Expr(e), a.clone().unwrap_or_else(|| label(e)))),
                Item::Star(t, pos) => {
                    let sc = &self.frames.last().unwrap().scope;
                    let v: Vec<usize> = match t {
                        None => sc.star.clone(),
                        Some(t) => (0..sc.cols.len()).filter(|i| sc.cols[*i].table.as_deref().is_some_and(|x| same_table(x, t))).collect(),
                    };
                    if v.is_empty() { return at(*pos, match t { Some(t) => err("42P01", format!("table {t} is not in the FROM clause")), None => err("42601", "SELECT * needs a FROM clause") }) }
                    let names: Vec<String> = v.iter().map(|i| sc.cols[*i].name.clone()).collect();
                    items.extend(v.into_iter().map(It::Col).zip(names));
                }
            }
        }
        let grouped = s.group.is_some() || s.having.is_some() || order.iter().any(|o| has_agg(&o.expr)) || items.iter().any(|(i, _)| matches!(i, It::Expr(e) if has_agg(e)));
        let mut sets = vec![];
        let mut base_keys = 0;
        if grouped {
            self.top().no_agg = "in GROUP BY";
            let mut keys: Vec<B> = vec![];
            let mut key = |s: &mut Self, e: &Expr| -> Res<usize> {
                let target = match &e.kind {
                    ExprKind::Lit(Value::Int(i), _) => {
                        if *i < 1 || *i as usize > items.len() { return at(e.pos, err("42P10", format!("position {i} is not in the select list"))) }
                        Some(*i as usize - 1)
                    }
                    ExprKind::Column(c) if c.len() == 1 && s.find_in(s.frames.len() - 1, c)?.is_none() => items.iter().position(|(_, n)| *n == c[0]),
                    _ => None,
                };
                let b = match target.map(|t| &items[t].0) { Some(It::Expr(x)) => s.expr(x)?, Some(It::Col(i)) => s.column(*i), None => s.expr(e)? };
                let b = settle(b)?;
                Ok(keys.iter().position(|k| *k == b).unwrap_or_else(|| { keys.push(b); keys.len() - 1 }))
            };
            sets.push(vec![]);
            for g in s.group.iter().flatten() {
                let alts = self.group_sets(g, &mut key)?;
                sets = sets.iter().flat_map(|a: &Vec<usize>| alts.iter().map(move |b| a.iter().chain(b).copied().collect())).collect();
                if sets.len() > 4096 { return err("54001", "too many grouping sets") }
            }
            base_keys = keys.len();
            self.top().agg = Some(AggState { keys, aggs: vec![], inside: false });
        }
        self.top().no_agg = "";
        let having = s.having.as_ref().map(|h| self.bool(h)).transpose()?;
        self.top().wins = Some(vec![]);
        let mut proj = vec![];
        let mut cols = vec![];
        for (i, n) in &items {
            let b = match i { It::Col(c) => self.column_checked(*c, 0)?, It::Expr(e) => self.expr(e)? };
            let b = match want.get(proj.len()) { Some(t) if b.ty == Type::Unknown => coerce(b, *t, Cast::Assignment)?, _ => settle(b)? };
            cols.push((n.clone(), b.ty));
            proj.push(b);
        }
        // sort keys are extra output columns, dropped after sorting
        let extra = |s: &mut Self, e: &Expr, proj: &mut Vec<B>| -> Res<B> {
            let i = match &e.kind {
                ExprKind::Lit(Value::Int(i), _) => return s.ordinal(*i, &cols, e.pos),
                ExprKind::Column(c) if c.len() == 1 && cols.iter().any(|(n, _)| *n == c[0]) => {
                    let hits: Vec<usize> = (0..cols.len()).filter(|i| cols[*i].0 == c[0]).collect();
                    if hits.iter().any(|h| proj[*h] != proj[hits[0]]) { return at(e.pos, err("42702", format!("ORDER BY {} is ambiguous", c[0]))) }
                    hits[0]
                }
                _ => {
                    let b = settle(s.expr(e)?)?;
                    match proj.iter().position(|p| *p == b) {
                        Some(i) => i,
                        None => { proj.push(b); proj.len() - 1 }
                    }
                }
            };
            Ok(B { ty: proj[i].ty, k: BK::Ref(0, Src::Row, i) })
        };
        let visible = proj.len();
        let mut sort = vec![];
        for o in order { let b = extra(self, &o.expr, &mut proj)?; sort.push((b, o.desc, o.nulls_first.unwrap_or(o.desc))) }
        if s.distinct && proj.len() > visible { return err("42P10", "with SELECT DISTINCT, ORDER BY expressions must be in the select list") }
        let distinct_on = s.distinct_on.iter().map(|e| extra(self, e, &mut proj)).collect::<Res<Vec<_>>>()?;
        if !sort.is_empty() && !distinct_on.iter().enumerate().all(|(i, _)| sort.get(i).map_or(true, |k| distinct_on.contains(&k.0))) { return err("42P10", "SELECT DISTINCT ON expressions must match the first ORDER BY expressions") }
        let f = self.top();
        let wins = f.wins.take().unwrap();
        let group = f.agg.take().map(|a| {
            // columns that depend on the keys come along in every grouping set
            for s in &mut sets { s.extend(base_keys..a.keys.len()) }
            GroupPlan { keys: a.keys, sets, aggs: a.aggs }
        });
        let from = std::mem::replace(from, FromPlan::One);
        Ok(Plan { cols, ctes: vec![], body: Node::Select(Box::new(SelectPlan { from, filter, group, having, wins, proj, distinct: s.distinct })), sort, distinct_on, limit: None, offset: None, ties: false })
    }
    #[allow(clippy::type_complexity)]
    fn group_sets(&mut self, g: &Group, key: &mut dyn FnMut(&mut Self, &Expr) -> Res<usize>) -> Res<Vec<Vec<usize>>> {
        let mut part = |s: &mut Self, v: &Vec<Expr>| v.iter().map(|e| key(s, e)).collect::<Res<Vec<usize>>>();
        Ok(match g {
            Group::Exprs(v) => vec![part(self, v)?],
            Group::Rollup(v) => { let p = v.iter().map(|x| part(self, x)).collect::<Res<Vec<_>>>()?; (0..=p.len()).rev().map(|n| p[..n].concat()).collect() }
            Group::Cube(v) => {
                if v.len() > 12 { return err("54001", "CUBE is limited to 12 elements") }
                let p = v.iter().map(|x| part(self, x)).collect::<Res<Vec<_>>>()?;
                (0..1usize << p.len()).rev().map(|m| (0..p.len()).filter(|i| m >> (p.len() - 1 - i) & 1 == 1).flat_map(|i| p[i].clone()).collect()).collect()
            }
            Group::Sets(v) => { let mut o = vec![]; for g in v { o.extend(self.group_sets(g, key)?) } o }
        })
    }

    // ---- FROM ----

    pub fn from_list(&mut self, v: &[From]) -> Res<(FromPlan, Scope)> {
        let mut it = v.iter();
        let Some(f) = it.next() else { return Ok((FromPlan::One, Scope::default())) };
        let mut acc = self.from(f, None)?;
        for f in it { acc = self.join(acc, f, JoinKind::Inner, &On::None)? }
        let mut names: Vec<&str> = vec![];
        let mut last = "";
        for c in &acc.1.cols {
            let t = c.table.as_deref().unwrap_or("");
            if t != last && !t.is_empty() { if names.contains(&t) { return err("42712", format!("table name {t} is used more than once")) } names.push(t) }
            last = t;
        }
        Ok(acc)
    }
    fn named(&mut self, name: &str, a: &Alias) -> Res<(FromPlan, Scope)> {
        let (plan, cols, base) = if let Some(c) = self.ctes.iter().rev().find(|c| c.name == name) {
            self.volatile |= c.volatile;
            (FromPlan::Cte(c.id), c.cols.clone(), false)
        } else if let Some(t) = self.db.tables.get(name) {
            (FromPlan::Scan { table: name.into(), ids: false, tests: vec![] }, t.cols.iter().map(|c| (c.name.clone(), c.ty)).collect(), true)
        } else if let Some(v) = self.db.views.get(name) {
            // a view sees neither the caller's columns nor its WITH queries
            let mut b = Binder { db: self.db, frames: vec![], ctes: vec![], next: self.next, low: usize::MAX, volatile: false, want: None, slots: None };
            let p = b.query(&v.query)?;
            self.next = b.next;
            let cols = p.cols.iter().enumerate().map(|(i, c)| (v.cols.get(i).unwrap_or(&c.0).clone(), c.1)).collect();
            (FromPlan::Query(Box::new(p)), cols, false)
        } else { return self.unknown_table(name) };
        self.aliased(cols, a, name, base).map(|s| (plan, s))
    }
    fn aliased(&self, cols: Vec<(String, Type)>, a: &Alias, name: &str, base: bool) -> Res<Scope> {
        if a.cols.len() > cols.len() { return err("42P10", format!("{} has {} columns but {} names", a.name.as_deref().unwrap_or(name), cols.len(), a.cols.len())) }
        let mut s = Scope::default();
        let table = a.name.clone().or_else(|| (!name.is_empty()).then(|| name.to_string()));
        for (i, (n, ty)) in cols.into_iter().enumerate() { s.push(Col { table: table.clone(), name: a.cols.get(i).cloned().unwrap_or(n), ty, merged: false, base: base.then(|| (name.to_string(), i)) }) }
        Ok(s)
    }
    fn from(&mut self, f: &From, left: Option<&Scope>) -> Res<(FromPlan, Scope)> {
        match f {
            From::Table(n, a, pos) => at(*pos, self.named(n, a)),
            From::Query(q, a, _) => { let p = self.query(q)?; let s = self.aliased(p.cols.clone(), a, "", false)?; Ok((FromPlan::Query(Box::new(p)), s)) }
            From::Call(n, args, a, pos) => {
                if n != "GENERATE_SERIES" || !(2..=3).contains(&args.len()) { return at(*pos, unsupported(format!("table function {n}"))) }
                let v = args.iter().map(|e| self.expr(e)).collect::<Res<Vec<_>>>()?;
                let (v, t) = if v[0].ty == Type::Date || v[0].ty == Type::Timestamp {
                    if v.len() < 3 { return at(*pos, err("42883", "GENERATE_SERIES over timestamps needs a step")) }
                    let mut it = v.into_iter();
                    (vec![coerce(it.next().unwrap(), Type::Timestamp, Cast::Implicit)?, coerce(it.next().unwrap(), Type::Timestamp, Cast::Implicit)?, coerce(it.next().unwrap(), Type::Interval, Cast::Implicit)?], Type::Timestamp)
                } else { unify(v, "GENERATE_SERIES")? };
                if !matches!(t, Type::Int | Type::BigInt | Type::SmallInt | Type::Numeric(_) | Type::Timestamp) { return at(*pos, err("42883", format!("GENERATE_SERIES does not work on {t}"))) }
                let name = a.name.clone().unwrap_or(n.clone());
                Ok((FromPlan::Series(v), self.aliased(vec![(name.clone(), t)], a, &name, false)?))
            }
            From::Join(l, r, kind, on) => { let l = self.from(l, left)?; self.join(l, r, *kind, on) }
        }
    }
    fn join(&mut self, (lp, ls): (FromPlan, Scope), r: &From, kind: JoinKind, on: &On) -> Res<(FromPlan, Scope)> {
        let lateral = matches!(r, From::Query(_, _, true) | From::Call(..));
        if lateral && matches!(kind, JoinKind::Right | JoinKind::Full) { return err("42P10", "LATERAL needs an inner or left join") }
        let (rp, rs) = if lateral {
            self.push_scope(ls.clone());
            self.top().no_agg = "in FROM";
            let r = self.from(r, Some(&ls));
            self.pop_scope();
            r?
        } else { self.from(r, None)? };
        let (lw, rw) = (ls.cols.len(), rs.cols.len());
        let using: Option<Vec<String>> = match on {
            On::Using(v) => Some(v.clone()),
            On::Natural => Some(ls.star.iter().map(|i| ls.cols[*i].name.clone()).filter(|n| rs.star.iter().any(|j| rs.cols[*j].name == *n)).collect()),
            _ => None,
        };
        let (mut eq, mut rest) = (vec![], None);
        let mut merged = vec![];
        if let Some(names) = &using {
            for n in names {
                let one = |s: &Scope, side: &str| -> Res<usize> {
                    let v: Vec<usize> = (0..s.cols.len()).filter(|i| s.cols[*i].name == *n && !s.cols[*i].merged).collect();
                    match v[..] { [i] => Ok(i), [] => err("42703", format!("column {n} in USING does not exist on the {side}")), _ => err("42702", format!("column {n} in USING is ambiguous on the {side}")) }
                };
                let (i, j) = (one(&ls, "left")?, one(&rs, "right")?);
                let l = B { ty: ls.cols[i].ty, k: BK::Ref(0, Src::Row, i) };
                let r = B { ty: rs.cols[j].ty, k: BK::Ref(0, Src::Row, j + lw) };
                let (v, t) = unify(vec![l.clone(), r.clone()], "USING")?;
                let c = B { ty: Type::Bool, k: BK::Cmp(Op::Eq, bx(v[0].clone()), bx(v[1].clone())) };
                add_join_cond(self.no_pad(c)?, lw, &mut eq, &mut rest);
                let value = match kind {
                    JoinKind::Inner | JoinKind::Left => coerce(l, t, Cast::Implicit)?,
                    JoinKind::Right => coerce(r, t, Cast::Implicit)?,
                    JoinKind::Full => B { ty: t, k: BK::Case(vec![(B { ty: Type::Bool, k: BK::Not(bx(B { ty: Type::Bool, k: BK::IsNull(bx(l)) })) }, v[0].clone())], Some(bx(v[1].clone()))) },
                };
                merged.push((n.clone(), i, j + lw, value));
            }
        }
        let mut scope = ls.join(rs);
        if let On::Expr(e) = on {
            self.push_scope(scope);
            self.top().no_agg = "in JOIN conditions";
            let b = self.bool(e);
            scope = self.pop_scope();
            let mut c = vec![];
            conjuncts(b?, &mut c);
            for c in c { add_join_cond(c, lw, &mut eq, &mut rest) }
        }
        // conditions on one side only can be tested before joining, if that side is not padded with NULLs
        let (mut lp, mut rp) = (lp, rp);
        let mut c = vec![];
        if let Some(r) = rest.take() { conjuncts(r, &mut c) }
        for c in c {
            let left = match span(&c) {
                Some((lo, hi)) if lo != usize::MAX && hi < lw && kind == JoinKind::Inner => lp.push(c),
                Some((lo, _)) if lo != usize::MAX && matches!(kind, JoinKind::Inner | JoinKind::Left) => push_right(&mut rp, lateral, lw, lo, c),
                _ => Some(c),
            };
            rest = and_all(rest.into_iter().chain(left).collect());
        }
        let mut plan = FromPlan::Join { l: Box::new(lp), r: Box::new(rp), kind, lateral, eq, rest, lw, rw };
        if !merged.is_empty() {
            let mut star = vec![];
            let mut exprs = vec![];
            for (name, i, j, v) in merged {
                scope.cols[i].merged = true;
                scope.cols[j].merged = true;
                scope.star.retain(|s| *s != i && *s != j);
                star.push(scope.cols.len());
                scope.cols.push(Col { table: None, name, ty: v.ty, merged: false, base: None });
                exprs.push(v);
            }
            star.extend(&scope.star);
            scope.star = star;
            plan = FromPlan::Map(Box::new(plan), exprs);
        }
        Ok((plan, scope))
    }

    // ---- data change ----

    fn numbered(&mut self, name: &str, alias: Option<&str>) -> Res<(FromPlan, Scope)> {
        let mut s = self.table_scope(name, alias)?;
        // the row number has no name a query could use
        s.cols.push(Col { table: None, name: String::new(), ty: Type::BigInt, merged: true, base: None });
        Ok((FromPlan::Scan { table: name.into(), ids: true, tests: vec![] }, s))
    }
    pub fn target(&mut self, name: &str, alias: Option<&str>, from: &[From]) -> Res<(FromPlan, Scope)> {
        let mut acc = self.numbered(name, alias)?;
        for f in from { acc = self.join(acc, f, JoinKind::Inner, &On::None)? }
        Ok(acc)
    }
    /// Source rows left-joined to the target; also where the target's row number is.
    pub fn merge_source(&mut self, name: &str, alias: Option<&str>, using: &From, on: &Expr) -> Res<(FromPlan, Scope, usize)> {
        let (l, ls) = self.from(using, None)?;
        let (r, rs) = self.numbered(name, alias)?;
        let (lw, rw) = (ls.cols.len(), rs.cols.len());
        self.push_scope(ls.join(rs));
        self.top().no_agg = "in MERGE conditions";
        let b = self.bool(on);
        let scope = self.pop_scope();
        let (mut c, mut eq, mut rest) = (vec![], vec![], None);
        conjuncts(b?, &mut c);
        for c in c { add_join_cond(c, lw, &mut eq, &mut rest) }
        Ok((FromPlan::Join { l: Box::new(l), r: Box::new(r), kind: JoinKind::Left, lateral: false, eq, rest, lw, rw }, scope, lw + rw - 1))
    }
    pub fn returning(&mut self, items: &[Item], scope: Scope) -> Res<Plan> {
        self.push_scope(scope);
        let s = Select { items: items.to_vec(), ..Select::default() };
        if s.items.iter().any(|i| matches!(i, Item::Expr(e, _) if has_agg(e))) { return err("42803", "aggregate functions are not allowed in RETURNING") }
        self.select_in(&s, &[], &mut FromPlan::One, &[])
    }
    /// Column `i` of an `n`-column subquery that returns one row.
    pub fn sub_column(&mut self, q: &Query, i: usize, n: usize) -> Res<B> {
        let mut b = self.sub(q, SubKind::Exists, vec![])?;
        let BK::Sub(s) = &mut b.k else { unreachable!() };
        let p = (*s.plan).clone();
        if p.cols.len() != n { return err("42601", format!("{n} columns assigned from a subquery with {}", p.cols.len())) }
        let c = p.cols[i].clone();
        let proj = vec![B { ty: c.1, k: BK::Ref(0, Src::Row, i) }];
        let body = Node::Select(Box::new(SelectPlan { from: FromPlan::Query(Box::new(p)), filter: None, group: None, having: None, wins: vec![], proj, distinct: false }));
        s.plan = Rc::new(Plan { cols: vec![c.clone()], ctes: vec![], body, sort: vec![], distinct_on: vec![], limit: None, offset: None, ties: false });
        s.kind = SubKind::Scalar;
        Ok(B { ty: c.1, k: b.k })
    }

    // ---- names ----

    fn find_in(&self, f: usize, c: &[String]) -> Res<Option<usize>> {
        let (name, table) = (c.last().unwrap(), c[..c.len() - 1].join("."));
        let s = &self.frames[f].scope;
        let v: Vec<usize> = (0..s.cols.len()).filter(|i| s.cols[*i].name == *name && if table.is_empty() { !s.cols[*i].merged } else { s.cols[*i].table.as_deref().is_some_and(|t| same_table(t, &table)) }).collect();
        match v[..] { [] => Ok(None), [i] => Ok(Some(i)), _ => err("42702", format!("column {} is ambiguous", c.join("."))) }
    }
    fn resolve(&mut self, c: &[String]) -> Res<B> {
        for f in (0..self.frames.len()).rev() {
            if let Some(i) = self.find_in(f, c)? { self.low = self.low.min(f); return self.column_checked(i, self.frames.len() - 1 - f) }
        }
        let table = c[..c.len() - 1].join(".");
        if !table.is_empty() && !self.frames.iter().any(|f| f.scope.cols.iter().any(|c| c.table.as_deref().is_some_and(|t| same_table(t, &table)))) { return err("42P01", format!("table {table} is not in the FROM clause")) }
        // suggest a near miss
        let near = self.frames.iter().rev().flat_map(|f| &f.scope.cols).find(|x| x.name.eq_ignore_ascii_case(c.last().unwrap()) || distance(&x.name, c.last().unwrap()) == 1);
        err("42703", format!("column {} does not exist{}", c.join("."), near.map_or(String::new(), |n| format!(" (did you mean {}?)", n.name))))
    }
    fn column(&self, i: usize) -> B { B { ty: self.frames.last().unwrap().scope.cols[i].ty, k: BK::Ref(0, Src::Row, i) } }
    /// A column of the frame `depth` out, checked against that query's GROUP BY.
    fn column_checked(&mut self, i: usize, depth: usize) -> Res<B> {
        let n = self.frames.len() - 1 - depth;
        let db = self.db;
        let f = &mut self.frames[n];
        let col = &f.scope.cols[i];
        let ty = col.ty;
        let plain = B { ty, k: BK::Ref(0, Src::Row, i) };
        let Some(a) = f.agg.as_mut().filter(|a| !a.inside) else { return Ok(B { ty, k: BK::Ref(depth, Src::Row, i) }) };
        if let Some(k) = a.keys.iter().position(|k| *k == plain) { return Ok(B { ty, k: BK::Ref(depth, Src::Row, k) }) }
        // grouping by a primary key determines the table's other columns
        if let Some((table, _)) = &col.base {
            let t = &db.tables[table];
            if let Some(pk) = t.uniques.iter().find(|u| u.primary) {
                let alias = &col.table;
                let covered = pk.cols.iter().all(|p| f.scope.cols.iter().enumerate().any(|(j, c)| c.table == *alias && c.base.as_ref().is_some_and(|b| b.1 == *p) && a.keys.contains(&B { ty: c.ty, k: BK::Ref(0, Src::Row, j) })));
                if covered { a.keys.push(plain); return Ok(B { ty, k: BK::Ref(depth, Src::Row, a.keys.len() - 1) }) }
            }
        }
        err("42803", format!("column {} must appear in GROUP BY or be used in an aggregate function", col.name))
    }

    // ---- expressions ----

    pub fn bool(&mut self, e: &Expr) -> Res<B> { let b = self.expr(e)?; at(e.pos, coerce(b, Type::Bool, Cast::Implicit)) }
    pub fn expr(&mut self, e: &Expr) -> Res<B> { let r = self.expr_in(e); at(e.pos, r) }

    fn expr_in(&mut self, e: &Expr) -> Res<B> {
        use ExprKind as K;
        // after grouping, anything that matches a GROUP BY expression is that key
        if !self.frames.is_empty() && !matches!(e.kind, K::Lit(..) | K::Arg(_) | K::Column(_) | K::Agg(_) | K::Window(..) | K::Grouping(_)) && !has_agg(e) {
            if self.top().agg.as_ref().is_some_and(|a| !a.inside && a.keys.iter().any(|k| !matches!(k.k, BK::Ref(..)))) {
                self.top().agg.as_mut().unwrap().inside = true;
                let low = self.low;
                let b = self.expr_kind(e);
                self.low = low;
                let a = self.top().agg.as_mut().unwrap();
                a.inside = false;
                if let Some(i) = b.ok().and_then(|b| a.keys.iter().position(|k| *k == b)) { return Ok(B { ty: a.keys[i].ty, k: BK::Ref(0, Src::Row, i) }) }
            }
        }
        self.expr_kind(e)
    }
    fn b(&mut self, e: &Expr) -> Res<Box<B>> { self.expr(e).map(bx) }

    fn expr_kind(&mut self, e: &Expr) -> Res<B> {
        use ExprKind as K;
        let boolean = |k| Ok(B { ty: Type::Bool, k });
        match &e.kind {
            K::Lit(v, t) => {
                if let Some(s) = &self.slots { if let Some(i) = s.literal(e.pos, v, *t) { return Ok(B { ty: *t, k: BK::Param(s.slot(Slot { src: i, steps: vec![] }), s.clone()) }) } }
                Ok(konst(v.clone(), *t))
            }
            K::Arg(n) => match &self.slots { Some(s) => Ok(B { ty: Type::Unknown, k: BK::Param(s.slot(Slot { src: *n, steps: vec![] }), s.clone()) }), None => unsupported("a parameter here") },
            K::Column(c) => self.resolve(c),
            K::Default => err("42601", "DEFAULT is only allowed as a value in INSERT, UPDATE and MERGE"),
            K::Row(_) => unsupported("a row value here"),
            K::And(a, b) => { let (a, b) = (self.bool(a)?, self.bool(b)?); boolean(BK::And(bx(a), bx(b))) }
            K::Or(a, b) => { let (a, b) = (self.bool(a)?, self.bool(b)?); boolean(BK::Or(bx(a), bx(b))) }
            K::Not(a) => { let a = self.bool(a)?; boolean(BK::Not(bx(a))) }
            K::IsTruth(a, t) => { let a = self.bool(a)?; boolean(BK::IsTruth(bx(a), *t)) }
            K::IsNull(a) => {
                if let K::Row(v) = &a.kind { let v = v.iter().map(|x| Ok(B { ty: Type::Bool, k: BK::IsNull(self.b(x)?) })).collect::<Res<_>>()?; return Ok(and_all(v).unwrap()) }
                let a = self.b(a)?;
                boolean(BK::IsNull(a))
            }
            K::Neg(a) => {
                let a = self.expr(a)?;
                if let BK::Const(Value::Int(i)) = a.k { return Ok(konst(Value::Int(-i), a.ty)) }
                if let (BK::Param(i, s), true) = (&a.k, a.ty.is_whole()) { return Ok(B { ty: a.ty, k: BK::Param(s.then(*i, Step::Neg(a.ty)), s.clone()) }) }
                let a = if a.ty == Type::Unknown { coerce(a, Type::Double, Cast::Implicit)? } else { a };
                if !a.ty.is_num() && a.ty != Type::Interval { return err("42883", format!("cannot negate {}", a.ty)) }
                Ok(B { ty: if let Type::Numeric(_) = a.ty { Type::Numeric(None) } else { a.ty }, k: BK::Neg(bx(a)) })
            }
            K::Bin(op @ (Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge), a, b) => self.compare(*op, a, b),
            K::Bin(op, a, b) => { let (a, b) = (self.expr(a)?, self.expr(b)?); arith(*op, a, b) }
            K::Distinct(a, b) => {
                if let (K::Row(x), K::Row(y)) = (&a.kind, &b.kind) {
                    if x.len() != y.len() { return err("42601", "rows differ in length") }
                    let v = x.iter().zip(y).map(|(x, y)| self.expr_kind(&Expr { pos: e.pos, kind: K::Distinct(Box::new(x.clone()), Box::new(y.clone())) })).collect::<Res<Vec<_>>>()?;
                    return Ok(v.into_iter().reduce(|a, b| B { ty: Type::Bool, k: BK::Or(bx(a), bx(b)) }).unwrap());
                }
                let v = vec![self.expr(a)?, self.expr(b)?];
                let mut v = unify(v, "IS DISTINCT FROM")?.0.into_iter();
                boolean(BK::Distinct(bx(v.next().unwrap()), bx(v.next().unwrap())))
            }
            K::InList(a, l) => {
                if matches!(a.kind, K::Row(_)) {
                    let v = l.iter().map(|x| self.compare(Op::Eq, a, x)).collect::<Res<Vec<_>>>()?;
                    return Ok(v.into_iter().reduce(|a, b| B { ty: Type::Bool, k: BK::Or(bx(a), bx(b)) }).unwrap());
                }
                let mut v = vec![self.expr(a)?];
                for x in l { v.push(self.expr(x)?) }
                let (v, _) = unify(v, "IN")?;
                let mut v = v.into_iter().map(|b| self.no_pad(b)).collect::<Res<Vec<_>>>()?;
                let a = v.remove(0);
                boolean(BK::In(bx(a), v))
            }
            K::Exists(q) => self.sub(q, SubKind::Exists, vec![]),
            K::Scalar(q) => self.sub(q, SubKind::Scalar, vec![]),
            K::Quantified(a, op, all, q) => {
                let lhs = match &a.kind { K::Row(v) => v.iter().map(|x| self.expr(x)).collect::<Res<_>>()?, _ => vec![self.expr(a)?] };
                if lhs.len() > 1 && !matches!(op, Op::Eq | Op::Ne) { return unsupported("comparing rows by order with a subquery") }
                self.sub(q, SubKind::Quant(*op, *all), lhs)
            }
            K::Case(w, els) => {
                let mut conds = vec![];
                let mut vals = vec![];
                for (c, v) in w { conds.push(self.bool(c)?); vals.push(self.expr(v)?) }
                if let Some(e) = els { vals.push(self.expr(e)?) }
                let (vals, ty) = unify(vals, "CASE")?;
                let mut it = vals.into_iter();
                let whens = conds.into_iter().map(|c| (c, it.next().unwrap())).collect();
                Ok(B { ty, k: BK::Case(whens, it.next().map(bx)) })
            }
            K::Cast(a, t) => { let a = self.expr(a)?; let from = a.ty; coerce(a, *t, Cast::Explicit).map_err(|x| if x.code == "42804" { Error::new("42846", format!("cannot cast {from} to {t}"), None) } else { x }) }
            K::Call(n, args) => self.call(n, args),
            K::Agg(a) => self.agg(a),
            K::Grouping(v) => {
                let v = v.iter().map(|x| match self.expr(x)?.k { BK::Ref(0, Src::Row, i) => Ok(i), _ => err("42803", "arguments to GROUPING must be GROUP BY expressions") }).collect::<Res<Vec<_>>>()?;
                let Some(a) = self.top().agg.as_mut() else { return err("42803", "GROUPING needs a GROUP BY") };
                let p = AggPlan { name: "GROUPING", args: vec![], distinct: false, filter: None, order: vec![], ty: Type::Int, grouping: v };
                a.aggs.push(p);
                Ok(B { ty: Type::Int, k: BK::Ref(0, Src::Agg, a.aggs.len() - 1) })
            }
            K::Window(f, w) => self.window(f, w),
        }
    }

    /// CHAR(n) compares without its padding.
    fn no_pad(&self, b: B) -> Res<B> {
        match b.k {
            BK::Cmp(op, l, r) => Ok(B { ty: b.ty, k: BK::Cmp(op, bx(self.no_pad(*l)?), bx(self.no_pad(*r)?)) }),
            _ if matches!(b.ty, Type::Char(_)) => coerce(b, Type::Text, Cast::Implicit),
            _ => Ok(b),
        }
    }
    fn compare(&mut self, op: Op, a: &Expr, b: &Expr) -> Res<B> {
        let boolean = |k| B { ty: Type::Bool, k };
        if let (ExprKind::Row(x), ExprKind::Row(y)) = (&a.kind, &b.kind) {
            if x.len() != y.len() { return err("42601", format!("rows differ in length: {} and {}", x.len(), y.len())) }
            let eq = x.iter().zip(y).map(|(x, y)| self.compare(Op::Eq, x, y)).collect::<Res<Vec<_>>>()?;
            return Ok(match op {
                Op::Eq => and_all(eq).unwrap(),
                Op::Ne => boolean(BK::Not(bx(and_all(eq).unwrap()))),
                _ => {
                    // (a, b) < (c, d)  is  a < c OR (a = c AND b < d)
                    let strict = match op { Op::Lt | Op::Le => Op::Lt, _ => Op::Gt };
                    let n = x.len();
                    let mut r = self.compare(op, &x[n - 1], &y[n - 1])?;
                    for i in (0..n - 1).rev() { r = boolean(BK::Or(bx(self.compare(strict, &x[i], &y[i])?), bx(boolean(BK::And(bx(eq[i].clone()), bx(r)))))) }
                    r
                }
            });
        }
        // (a, b) = (SELECT ...)
        if let (ExprKind::Row(x), ExprKind::Scalar(q)) = (&a.kind, &b.kind) {
            let lhs = x.iter().map(|x| self.expr(x)).collect::<Res<_>>()?;
            if !matches!(op, Op::Eq) { return unsupported("comparing rows by order with a subquery") }
            return self.sub(q, SubKind::Quant(op, false), lhs);
        }
        let (a, b) = (self.expr(a)?, self.expr(b)?);
        let Some(t) = a.ty.common(b.ty) else { return err("42883", format!("cannot compare {} with {}", a.ty, b.ty)) };
        let t = if t == Type::Unknown { Type::Text } else { t };
        let c = boolean(BK::Cmp(op, bx(coerce(a, t, Cast::Implicit)?), bx(coerce(b, t, Cast::Implicit)?)));
        self.no_pad(c)
    }
    fn sub(&mut self, q: &Query, kind: SubKind, mut lhs: Vec<B>) -> Res<B> {
        let base = self.frames.len();
        let (low, vol) = (std::mem::replace(&mut self.low, usize::MAX), std::mem::replace(&mut self.volatile, false));
        let mut plan = self.query(q)?;
        let cached = self.low >= base && !self.volatile;
        self.low = self.low.min(low);
        self.volatile |= vol;
        let ty = match kind {
            SubKind::Exists => Type::Bool,
            SubKind::Scalar => { if plan.cols.len() != 1 { return err("42601", format!("scalar subquery returns {} columns", plan.cols.len())) } plan.cols[0].1 }
            SubKind::Quant(..) => {
                if plan.cols.len() != lhs.len() { return err("42601", format!("subquery has {} columns but {} expected", plan.cols.len(), lhs.len())) }
                let mut types = vec![];
                for (l, c) in lhs.iter_mut().zip(&plan.cols) {
                    let Some(t) = l.ty.common(c.1) else { return err("42883", format!("cannot compare {} with {}", l.ty, c.1)) };
                    let t = if matches!(t, Type::Char(_)) { Type::Text } else { t };
                    *l = coerce(l.clone(), t, Cast::Implicit)?;
                    types.push(t);
                }
                plan = recast(plan, &types)?;
                Type::Bool
            }
        };
        let id = self.id();
        Ok(B { ty, k: BK::Sub(Sub { id, plan: Rc::new(plan), kind, lhs, cached }) })
    }
    fn call(&mut self, n: &str, args: &[Expr]) -> Res<B> {
        let a = args.iter().map(|x| self.expr(x)).collect::<Res<Vec<_>>>()?;
        match (n, a.len()) {
            ("COALESCE", 1..) => {
                let (mut v, ty) = unify(a, "COALESCE")?;
                let last = v.pop().unwrap();
                let whens = v.into_iter().map(|b| (B { ty: Type::Bool, k: BK::Not(bx(B { ty: Type::Bool, k: BK::IsNull(bx(b.clone())) })) }, b)).collect::<Vec<_>>();
                return Ok(if whens.is_empty() { last } else { B { ty, k: BK::Case(whens, Some(bx(last))) } });
            }
            ("NULLIF", 2) => {
                let first = settle(a[0].clone())?;
                let c = self.compare(Op::Eq, &args[0], &args[1])?;
                return Ok(B { ty: first.ty, k: BK::Case(vec![(c, konst(Value::Null, first.ty))], Some(bx(first))) });
            }
            ("GREATEST" | "LEAST", 1..) => { let (v, ty) = unify(a, n)?; return Ok(B { ty, k: BK::Extreme(n == "GREATEST", v) }) }
            ("MOD", 2) => { let mut i = a.into_iter(); return arith(Op::Mod, i.next().unwrap(), i.next().unwrap()) }
            ("ROW_NUMBER" | "RANK" | "DENSE_RANK" | "PERCENT_RANK" | "CUME_DIST" | "NTILE" | "LAG" | "LEAD" | "FIRST_VALUE" | "LAST_VALUE" | "NTH_VALUE", _) => return err("42809", format!("window function {n} needs an OVER clause")),
            _ => {}
        }
        let types: Vec<Type> = a.iter().map(|x| x.ty).collect();
        let list = || types.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(", ");
        let Some((name, params, ty)) = func::resolve(n, &types) else { return err("42883", format!("function {n}({}) does not exist", list())) };
        // anything can be concatenated
        let how = if name.starts_with("CONCAT") { Cast::Assignment } else { Cast::Implicit };
        let a = a.into_iter().zip(params).map(|(x, p)| coerce(x, p, how).map_err(|e| if e.code == "42804" { Error::new("42883", format!("function {n}({}) does not exist", list()), None) } else { e })).collect::<Res<_>>()?;
        Ok(B { ty, k: BK::Func(name, a) })
    }
    fn sort_keys(&mut self, o: &[Order]) -> Res<Vec<SortKey>> {
        o.iter().map(|o| Ok((settle(self.expr(&o.expr)?)?, o.desc, o.nulls_first.unwrap_or(o.desc)))).collect()
    }
    fn agg_plan(&mut self, a: &Agg) -> Res<AggPlan> {
        let mut args = a.args.iter().map(|x| self.expr(x)).collect::<Res<Vec<_>>>()?;
        if a.args.iter().any(has_agg) || a.filter.as_ref().is_some_and(has_agg) { return err("42803", "aggregate function calls cannot be nested") }
        let mut types: Vec<Type> = args.iter().map(|x| x.ty).collect();
        let mut name = a.name.as_str();
        if args.is_empty() && name != "COUNT" { return err("42883", format!("{name} needs an argument")) }
        if name == "COUNT" && args.len() == 1 && types[0] == Type::Unknown { args[0] = settle(args[0].clone())?; types[0] = Type::Text }
        // integer averages stay exact
        if let ("AVG" | "SUM", Some(Type::Unknown)) = (name, types.first()) { types[0] = Type::Double }
        let Some((params, ty)) = func::agg_type(name, &types) else { return err("42883", format!("aggregate {name}({}) does not exist", types.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(", "))) };
        let args = args.into_iter().zip(params).map(|(x, p)| coerce(x, p, Cast::Implicit)).collect::<Res<_>>()?;
        const NAMES: &[&str] = &["COUNT", "SUM", "AVG", "MIN", "MAX", "EVERY", "ANY", "SOME", "BOOL_AND", "BOOL_OR", "ANY_VALUE", "STRING_AGG", "STDDEV", "STDDEV_POP", "STDDEV_SAMP", "VARIANCE", "VAR_POP", "VAR_SAMP", "COVAR_POP", "COVAR_SAMP", "CORR", "REGR_SLOPE", "REGR_INTERCEPT", "REGR_COUNT", "REGR_R2", "REGR_AVGX", "REGR_AVGY", "REGR_SXX", "REGR_SYY", "REGR_SXY"];
        name = NAMES.iter().find(|n| **n == name).unwrap();
        let filter = a.filter.as_ref().map(|f| self.bool(f)).transpose()?;
        let order = self.sort_keys(&a.order)?;
        Ok(AggPlan { name: NAMES.iter().find(|n| **n == name).unwrap(), args, distinct: a.distinct, filter, order, ty, grouping: vec![] })
    }
    fn agg(&mut self, a: &Agg) -> Res<B> {
        if self.frames.is_empty() { return err("42803", "aggregate functions are not allowed here") }
        let f = self.top();
        let place = f.no_agg;
        let Some(s) = f.agg.as_mut() else { return err("42803", format!("aggregate functions are not allowed {place}")) };
        if s.inside { return err("42803", "aggregate function calls cannot be nested") }
        s.inside = true;
        let p = self.agg_plan(a);
        let s = self.top().agg.as_mut().unwrap();
        s.inside = false;
        let p = p?;
        // an aggregate whose columns are all from an outer query is computed by that query
        let mut depth = usize::MAX;
        for a in &p.args { walk(a, &mut |x| if let BK::Ref(d, ..) = x.k { depth = depth.min(d) }); }
        if depth != usize::MAX && depth > 0 { return unsupported("an aggregate over an outer query's columns") }
        let ty = p.ty;
        let i = s.aggs.iter().position(|x| *x == p).unwrap_or_else(|| { s.aggs.push(p); s.aggs.len() - 1 });
        Ok(B { ty, k: BK::Ref(0, Src::Agg, i) })
    }
    fn window(&mut self, f: &Expr, w: &Window) -> Res<B> {
        if self.frames.last().map_or(true, |f| f.wins.is_none()) { return err("42P20", "window functions are only allowed in the select list and ORDER BY") }
        let mut w = w.clone();
        let mut hops = 0;
        while let Some(b) = w.base.take() {
            let Some((_, d)) = self.top().windows.iter().find(|x| x.0 == b).cloned() else { return err("42704", format!("window {b} does not exist")) };
            if !w.partition.is_empty() || (!w.order.is_empty() && !d.order.is_empty()) { return err("42P20", format!("cannot override the definition of window {b}")) }
            w = Window { base: d.base, partition: d.partition, order: if w.order.is_empty() { d.order } else { w.order }, frame: w.frame.or(d.frame) };
            hops += 1;
            if hops > 100 { return err("42P20", "window definitions refer to each other") }
        }
        let wins = self.top().wins.take();
        let r = self.window_in(f, &w);
        self.top().wins = wins;
        let (p, ty) = r?;
        let v = self.top().wins.as_mut().unwrap();
        let i = v.iter().position(|x| *x == p).unwrap_or_else(|| { v.push(p); v.len() - 1 });
        Ok(B { ty, k: BK::Ref(0, Src::Win, i) })
    }
    fn window_in(&mut self, f: &Expr, w: &Window) -> Res<(WinPlan, Type)> {
        let (func, args, agg, ty): (&'static str, Vec<B>, Option<AggPlan>, Type) = match &f.kind {
            ExprKind::Agg(a) => {
                if a.distinct || !a.order.is_empty() { return unsupported("DISTINCT or ORDER BY in a window aggregate") }
                // arguments may themselves be aggregates of the grouped query
                let mut args = vec![];
                for x in &a.args { args.push(self.expr(x)?) }
                let types: Vec<Type> = args.iter().map(|x| x.ty).collect();
                let Some((params, ty)) = func::agg_type(&a.name, &types) else { return err("42883", format!("aggregate {}({}) does not exist", a.name, types.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(", "))) };
                let args = args.into_iter().zip(params).map(|(x, p)| coerce(x, p, Cast::Implicit)).collect::<Res<_>>()?;
                let filter = a.filter.as_ref().map(|f| self.bool(f)).transpose()?;
                let name = ["COUNT", "SUM", "AVG", "MIN", "MAX", "EVERY", "ANY", "SOME", "BOOL_AND", "BOOL_OR", "ANY_VALUE", "STRING_AGG", "STDDEV", "STDDEV_POP", "STDDEV_SAMP", "VARIANCE", "VAR_POP", "VAR_SAMP"].into_iter().find(|n| *n == a.name);
                let Some(name) = name else { return unsupported(format!("{} as a window function", a.name)) };
                ("AGG", vec![], Some(AggPlan { name, args, distinct: false, filter, order: vec![], ty, grouping: vec![] }), ty)
            }
            ExprKind::Call(n, a) => {
                let mut v = a.iter().map(|x| self.expr(x)).collect::<Res<Vec<_>>>()?;
                let big = |v: &mut Vec<B>, i: usize| -> Res<()> { if let Some(b) = v.get(i).cloned() { v[i] = coerce(b, Type::Int, Cast::Implicit)? } Ok(()) };
                let (name, n_args, ty) = match n.as_str() {
                    "ROW_NUMBER" => ("ROW_NUMBER", 0..=0, Type::BigInt), "RANK" => ("RANK", 0..=0, Type::BigInt), "DENSE_RANK" => ("DENSE_RANK", 0..=0, Type::BigInt),
                    "PERCENT_RANK" => ("PERCENT_RANK", 0..=0, Type::Double), "CUME_DIST" => ("CUME_DIST", 0..=0, Type::Double),
                    "NTILE" => { big(&mut v, 0)?; ("NTILE", 1..=1, Type::Int) }
                    "LAG" | "LEAD" => {
                        big(&mut v, 1)?;
                        if let Some(d) = v.get(2).cloned() { let (u, _) = unify(vec![v[0].clone(), d], n)?; let mut u = u.into_iter(); v[0] = u.next().unwrap(); v[2] = u.next().unwrap() }
                        if let Some(a) = v.first().cloned() { v[0] = settle(a)? }
                        (if n == "LAG" { "LAG" } else { "LEAD" }, 1..=3, v.first().map_or(Type::Text, |a| a.ty))
                    }
                    "FIRST_VALUE" | "LAST_VALUE" | "NTH_VALUE" => {
                        big(&mut v, 1)?;
                        if let Some(a) = v.first().cloned() { v[0] = settle(a)? }
                        let nth = n == "NTH_VALUE";
                        (match n.as_str() { "FIRST_VALUE" => "FIRST_VALUE", "LAST_VALUE" => "LAST_VALUE", _ => "NTH_VALUE" }, if nth { 2..=2 } else { 1..=1 }, v.first().map_or(Type::Text, |a| a.ty))
                    }
                    _ => return err("42809", format!("{n} is not a window function")),
                };
                if !n_args.contains(&v.len()) { return err("42883", format!("wrong number of arguments for {n}")) }
                (name, v, None, ty)
            }
            _ => return err("42809", "OVER needs a window or aggregate function"),
        };
        let partition = w.partition.iter().map(|e| settle(self.expr(e)?)).collect::<Res<_>>()?;
        let order = self.sort_keys(&w.order)?;
        let bound = |s: &mut Self, b: &Bound, unit: Unit| -> Res<BoundPlan> {
            let mut off = |e: &Expr| -> Res<B> {
                let b = s.expr(e)?;
                if unit != Unit::Range { return at(e.pos, coerce(b, Type::BigInt, Cast::Implicit)) }
                if order.len() != 1 { return err("42P20", "RANGE with an offset needs exactly one ORDER BY column") }
                let t = order[0].0.ty;
                let want = if matches!(t, Type::Date | Type::Timestamp | Type::Time) { Type::Interval } else if t.is_num() { t } else { return err("42883", format!("RANGE with an offset does not work on {t}")) };
                at(e.pos, coerce(b, want, Cast::Assignment))
            };
            Ok(match b { Bound::Start => BoundPlan::Start, Bound::End => BoundPlan::End, Bound::Current => BoundPlan::Current, Bound::Preceding(e) => BoundPlan::Preceding(off(e)?), Bound::Following(e) => BoundPlan::Following(off(e)?) })
        };
        let (unit, from, to, exclude) = match &w.frame {
            None => (Unit::Range, BoundPlan::Start, BoundPlan::Current, Exclude::None),
            Some(f) => {
                let rank = |b: &Bound| match b { Bound::Start => 0, Bound::Preceding(_) => 1, Bound::Current => 2, Bound::Following(_) => 3, Bound::End => 4 };
                if rank(&f.from) > rank(&f.to) || matches!(f.from, Bound::End) || matches!(f.to, Bound::Start) { return err("42P20", "window frame ends before it starts") }
                if f.unit == Unit::Groups && w.order.is_empty() { return err("42P20", "GROUPS needs an ORDER BY") }
                (f.unit, bound(self, &f.from, f.unit)?, bound(self, &f.to, f.unit)?, f.exclude)
            }
        };
        Ok((WinPlan { func, args, agg, partition, order, unit, from, to, exclude }, ty))
    }
}

fn same_table(have: &str, want: &str) -> bool { have == want || have.rsplit('.').next() == Some(want) }

fn arith(op: Op, a: B, b: B) -> Res<B> {
    use Type::*;
    let mk = |ty, a, b| Ok(B { ty, k: BK::Arith(op, bx(a), bx(b)) });
    let (ta, tb) = (a.ty, b.ty);
    let no = || err("42883", format!("operator does not exist: {ta} {} {tb}", match op { Op::Add => "+", Op::Sub => "-", Op::Mul => "*", Op::Div => "/", Op::Mod => "%", Op::Pow => "^", _ => "||" }));
    if op == Op::Concat {
        if !(ta.is_text() || tb.is_text() || ta == Unknown || tb == Unknown) { return no() }
        return mk(Text, coerce(a, Text, Cast::Assignment)?, coerce(b, Text, Cast::Assignment)?);
    }
    if op == Op::Pow { if !((ta.is_num() || ta == Unknown) && (tb.is_num() || tb == Unknown)) { return no() } return mk(Double, coerce(a, Double, Cast::Implicit)?, coerce(b, Double, Cast::Implicit)?) }
    match (ta, tb) {
        (Date, t) | (t, Date) if (t.is_int() || t == Unknown) && matches!(op, Op::Add | Op::Sub) => {
            if ta != Date && op == Op::Sub { return if ta == Unknown { mk(Int, coerce(a, Date, Cast::Implicit)?, b) } else { no() } }
            if t == Unknown && op == Op::Sub { return mk(Int, a, coerce(b, Date, Cast::Implicit)?) }
            if t == Unknown { return no() }
            return if ta == Date { mk(Date, a, b) } else { mk(Date, b, a) };
        }
        (Date, Date) if op == Op::Sub => return mk(Int, a, b),
        (Date | Timestamp, Date | Timestamp) if op == Op::Sub => return mk(Interval, coerce(a, Timestamp, Cast::Implicit)?, coerce(b, Timestamp, Cast::Implicit)?),
        (Date | Timestamp, Interval) if matches!(op, Op::Add | Op::Sub) => return mk(Timestamp, coerce(a, Timestamp, Cast::Implicit)?, b),
        (Interval, Date | Timestamp) if op == Op::Add => return mk(Timestamp, coerce(b, Timestamp, Cast::Implicit)?, a),
        (Date, Time) if op == Op::Add => return mk(Timestamp, coerce(a, Timestamp, Cast::Implicit)?, coerce(b, Interval, Cast::Assignment)?),
        (Time, Interval) if matches!(op, Op::Add | Op::Sub) => return mk(Time, a, b),
        (Interval, Time) if op == Op::Add => return mk(Time, b, a),
        (Time, Time) if op == Op::Sub => return mk(Interval, a, b),
        (Interval, Interval | Unknown) | (Unknown, Interval) if matches!(op, Op::Add | Op::Sub) => return mk(Interval, coerce(a, Interval, Cast::Implicit)?, coerce(b, Interval, Cast::Implicit)?),
        (Interval, t) if t.is_num() && matches!(op, Op::Mul | Op::Div) => return mk(Interval, a, coerce(b, Double, Cast::Implicit)?),
        (t, Interval) if t.is_num() && op == Op::Mul => return mk(Interval, b, coerce(a, Double, Cast::Implicit)?),
        _ => {}
    }
    let t = match ta.common(tb) { Some(Unknown) | None => return no(), Some(t) if t.is_num() => t, _ => return no() };
    if op == Op::Mod && t.is_float() { return no() }
    let t = if let Numeric(_) = t { Numeric(None) } else { t };
    mk(t, coerce(a, t, Cast::Implicit)?, coerce(b, t, Cast::Implicit)?)
}

pub fn with_filter(mut f: FromPlan, c: Option<B>) -> (FromPlan, Option<B>) {
    let mut v = vec![];
    if let Some(c) = c { conjuncts(c, &mut v) }
    let rest = v.into_iter().filter_map(|c| f.push(c)).collect();
    (f, and_all(rest))
}

/// Wraps a plan as the body of a fresh one.
fn nest(p: Plan) -> Plan { Plan { cols: p.cols.clone(), ctes: vec![], body: Node::Nested(Box::new(p)), sort: vec![], distinct_on: vec![], limit: None, offset: None, ties: false } }

/// Converts a plan's output columns.
pub fn recast(p: Plan, types: &[Type]) -> Res<Plan> { recast_how(p, types, Cast::Implicit) }
pub fn recast_how(p: Plan, types: &[Type], how: Cast) -> Res<Plan> {
    if p.cols.iter().zip(types).all(|(c, t)| c.1 == *t) { return Ok(p) }
    let cols: Vec<(String, Type)> = p.cols.iter().zip(types).map(|(c, t)| (c.0.clone(), *t)).collect();
    let proj: Vec<B> = p.cols.iter().zip(types).enumerate().map(|(i, (c, t))| coerce(B { ty: c.1, k: BK::Ref(0, Src::Row, i) }, *t, how).map_err(|e| { let m = format!("column {}: {}", c.0, e.message); e.saying(m) })).collect::<Res<_>>()?;
    // a plain SELECT can make the right type in the first place
    if let Node::Select(s) = &p.body {
        let plain = p.sort.is_empty() && p.distinct_on.is_empty() && p.limit.is_none() && p.offset.is_none() && !s.distinct && s.proj.len() == types.len();
        // a constant would be converted now, and fail even if there are no rows
        if plain && !s.proj.iter().zip(types).any(|(b, t)| b.ty != *t && (b.ty == Type::Unknown || matches!(b.k, BK::Const(_) | BK::Param(..)))) {
            let Plan { ctes, body: Node::Select(mut s), .. } = p else { unreachable!() };
            s.proj = s.proj.into_iter().zip(types).map(|(b, t)| coerce(b, *t, how)).collect::<Res<_>>()?;
            return Ok(Plan { cols, ctes, body: Node::Select(s), sort: vec![], distinct_on: vec![], limit: None, offset: None, ties: false });
        }
    }
    let body = Node::Select(Box::new(SelectPlan { from: FromPlan::Query(Box::new(p)), filter: None, group: None, having: None, wins: vec![], proj, distinct: false }));
    Ok(Plan { cols, ctes: vec![], body, sort: vec![], distinct_on: vec![], limit: None, offset: None, ties: false })
}

/// Does the query read a table of this name anywhere?
pub fn mentions(q: &Query, name: &str) -> bool { format!("{q:?}").contains(&format!("Table({name:?}, ")) }

fn distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    if a.len().abs_diff(b.len()) > 1 || a.len() < 3 { return 9 }
    let mut d: Vec<usize> = (0..=b.len()).collect();
    for i in 1..=a.len() {
        let mut p = std::mem::replace(&mut d[0], i);
        for j in 1..=b.len() { let c = d[j]; d[j] = (d[j] + 1).min(d[j - 1] + 1).min(p + (a[i - 1] != b[j - 1]) as usize); p = c }
    }
    d[b.len()]
}
