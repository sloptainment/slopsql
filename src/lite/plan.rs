//! Turns queries into plans: names become registers, and each table gets the best way to read it.
use super::ast::*;
use super::func::{self, Agg};
use super::schema::*;
use super::value::*;
use super::{fail, Conn, Res};
use crate::stack;
use crate::sqlite::{Cell, Collation};
use std::cell::{Cell as Flag, RefCell};
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// An expression ready to run. All rows live in one array of registers.
#[derive(Clone, Debug)]
pub enum X {
    Lit(Cell), Reg(usize), Bind(usize),
    Un(Un, Box<X>), Bin(Op, Box<X>, Box<X>),
    /// op, sides, the affinity both are given, collation
    Cmp(Op, Box<X>, Box<X>, Option<Aff>, Collation),
    And(Box<X>, Box<X>), Or(Box<X>, Box<X>),
    /// IS TRUE and its kin: the value looked for, and whether the answer is turned round
    Truth(Box<X>, bool, bool),
    Null(bool, Box<X>), Cast(Box<X>, String),
    In(bool, Box<X>, Vec<X>, Option<Aff>, Collation),
    /// rows on the left, and a query
    InSel(bool, Vec<X>, Rc<Sub>, Vec<(Option<Aff>, Collation)>),
    Case(/** worked out first and kept in a register, for what differs each time */ Option<Box<(X, usize)>>, Vec<(X, X)>, Option<Box<X>>),
    Fn(&'static str, Vec<X>, Vec<bool>, Collation),
    Row(Vec<X>), CmpRow(Op, Vec<X>, Vec<X>, Vec<(Option<Aff>, Collation)>),
    /// column `n` of a query's only row
    Sub(Rc<Sub>, usize), Exists(Rc<Sub>),
    Coalesce(Vec<X>),
    Raise(Conflict, Option<Box<X>>),
}
#[derive(Debug)]
pub struct Sub { pub id: usize, pub sel: Sel, /** registers of enclosing queries that it reads */ pub outer: Vec<usize>, /** has the same answer whenever `outer` is empty */ pub steady: bool }

#[derive(Debug)]
pub struct Sel { pub names: Vec<String>, pub meta: Vec<Meta>, pub body: Body, pub order: Vec<Sort>, pub limit: Option<X>, pub offset: Option<X> }
#[derive(Debug)]
pub enum Body { Values(Vec<Vec<X>>), Core(Box<Core_>), Compound(Box<Core_>, Vec<(Compound, Core_)>) }
/// A recursive or plain WITH query.
#[derive(Debug)]
pub struct CtePlan { pub id: usize, pub first: Vec<(Compound, Core_)>, pub step: Vec<(Compound, Core_)>, pub names: Vec<String>, pub order: Vec<Sort>, pub limit: Option<X>, pub offset: Option<X>, pub colls: Vec<Collation> }
/// By an output column or a value computed beside it.
#[derive(Debug, Clone)]
pub struct Sort { pub x: usize, pub desc: bool, pub first: bool, pub coll: Collation }
#[derive(Debug, Default)]
pub struct Core_ {
    pub values: Option<Vec<Vec<X>>>,
    pub levels: Vec<Level>, pub pre: Vec<X>, pub group: Option<Group>, pub having: Option<X>, pub wins: Vec<Win>,
    pub out: Vec<X>, /** values only for sorting, after the outputs */ pub extra: Vec<X>, pub distinct: bool, pub colls: Vec<Collation>,
    /// registers of this query that are looked at after grouping or windows
    pub keep: Vec<usize>, /** rows already come in order */ pub sorted: bool,
}
/// A condition on one column that can mostly be tested in the record, before anything is taken out of it.
#[derive(Debug)]
pub struct Quick { /** its place in the record */ pub at: usize, pub op: Option<Op>, /** what it is compared with, or the pattern of a LIKE; it does not depend on the row */ pub with: X, pub aff: Option<Aff>, /** the whole condition */ pub all: X }
#[derive(Debug)]
pub struct Group { /** the first value that is not NULL is the answer */ pub first: bool, pub keys: Vec<X>, pub colls: Vec<Collation>, pub aggs: Vec<AggPlan> }
#[derive(Debug)]
pub struct AggPlan { pub kind: Agg, pub distinct: bool, pub args: Vec<X>, pub json: Vec<bool>, pub coll: Collation, pub filter: Option<X>, pub order: Vec<(X, bool, bool, Collation)>, pub reg: usize, key: String }
#[derive(Debug)]
pub struct Win { pub name: String, pub agg: Option<Agg>, pub args: Vec<X>, pub json: Vec<bool>, pub coll: Collation, pub filter: Option<X>, pub partition: Vec<(X, Collation)>, pub order: Vec<(X, bool, bool, Collation)>, pub unit: Unit, pub from: End, pub to: End, pub exclude: Exclude, pub reg: usize }
#[derive(Debug)]
pub enum End { Start, Before(X), Current, After(X), End }

/// One source of a join, inside those before it.
#[derive(Debug)]
pub struct Level { pub id: usize, /** INDEXED BY or NOT INDEXED */ pub hint: Hint, pub src: Source, pub base: usize, pub width: usize, pub access: Access, pub left: bool, pub right: bool, /** for outer joins: what makes a match */ pub on: Vec<X>, pub tests: Vec<X>, pub need: Vec<bool>, /** generated columns to compute after reading */ pub made: Vec<(usize, X)>, pub defaults: Vec<(usize, X)>, /** for each place in the record read: the column it fills, if it is needed, and whether that holds floats */ pub slots: Vec<(usize, bool)>, /** columns of a compound query that are floats whatever a part of it gives */ pub reals: Vec<usize>, /** the conditions to test first */ pub quick: Vec<Quick> }
#[derive(Debug, Clone)]
pub enum Source { Table(Rc<Table>), Query(Rc<Sub>), /** the rows a WITH query has */ Cte(usize), Func(&'static str, Vec<X>) }
#[derive(Debug)]
pub enum Access {
    /// backwards?
    Scan(bool),
    Rowid(X), RowidIn(Vec<X>, Option<Rc<Sub>>),
    RowidRange(Option<(X, bool)>, Option<(X, bool)>, bool),
    /// equal columns, one of which may have several values, then bounds on the next
    Index { ix: Rc<Index>, eq: Vec<Probe>, lo: Option<(X, bool, Option<Aff>)>, hi: Option<(X, bool, Option<Aff>)>, rev: bool, covers: bool },
    /// a hash made on the spot, by these columns
    Hash(Vec<(usize, X, Option<Aff>, Collation)>),
}
#[derive(Debug)]
pub enum Probe { One(X, Option<Aff>, /** NULL matches NULL */ bool), Many(Vec<X>, Option<Rc<Sub>>, Option<Aff>) }

#[derive(Clone, Copy, Debug)]
pub struct Meta { pub aff: Option<Aff>, pub coll: Option<(Collation, bool)>, pub json: bool }
const PLAIN: Meta = Meta { aff: None, coll: None, json: false };

pub struct SCol { pub name: String, /** none for what is worked out */ pub aff: Option<Aff>, pub coll: Collation, /** the right side of USING */ pub hide: bool, /** not in `*` */ pub hidden: bool }
pub struct Src { /** the column that is the row id */ pub alias: Option<String>, pub name: String, pub db: Option<String>, pub cols: Vec<SCol>, pub base: usize, pub rowid: bool }
#[derive(Default)]
pub struct Scope<'u> {
    pub srcs: Vec<Src>, pub up: Option<&'u Scope<'u>>,
    /// names given to outputs, for when no column has the name
    pub(super) aliases: RefCell<Vec<(String, Expr)>>, pub(super) merged: Vec<(String, X, Meta)>,
    pub(super) used: RefCell<BTreeSet<usize>>,
    /// aggregates may be used, and land here
    pub(super) aggs: RefCell<Vec<AggPlan>>, pub(super) agg_ok: Flag<bool>, pub(super) wins: RefCell<Vec<Win>>, pub(super) win_ok: Flag<bool>, pub(super) windows: Vec<(String, Window)>,
}

pub struct Planner<'c> { pub c: &'c mut Conn, pub regs: usize, pub ids: usize, ctes: Vec<CteName>, views: usize, /** how many queries in each other are being planned */ nest: usize, /** the database whose names a view or trigger means */ pub home: Option<usize>, pub sql: Rc<str>, /** did it need a large stack? */ pub far: bool, /** is the next query the one that finds rows to change? */ pub finds: bool, /** INDEXED BY names an index that cannot be used */ stuck: bool, /** is this the body of a trigger? */ pub in_trigger: bool, /** in views and triggers: no parameters */ pub pure: bool, /** WITH queries that were used */ pub cte_log: Vec<Rc<CtePlan>>, cte_hits: std::collections::HashSet<usize>, joins: Vec<(X, Option<usize>, usize)>, fixed: bool, /** aggregates of an outer query, used in an inner one: where the registers of the outer one start */ lifted: HashMap<usize, usize>, /** the outputs of the query do not matter */ exists: bool, /** the tables that are read */ pub looked_at: Vec<(usize, u32)> }
struct CteName { name: String, state: CteState }
#[derive(Clone)]
enum CteState { Ready(Rc<CtePlan>, Vec<Meta>), /** being made; its columns */ Open(usize, Vec<String>), Todo(Cte, usize) }

/// What SQLite's parser already turns into 0, so that names in it need not exist.
fn never(e: &Expr) -> bool { match &e.k { Ex::Lit(Int(0)) => true, Ex::In(false, _, Set::List(v)) => v.is_empty(), Ex::Bin(Op::And, a, b) => never(a) || never(b), _ => false } }
/// A number that stands for an output in ORDER BY or GROUP BY.
fn ordinal(e: &Expr) -> Option<i64> { match &e.k { Ex::Lit(Int(n)) => i32::try_from(*n).ok().map(i64::from), Ex::Un(Un::Neg, a) => ordinal(a).map(|n| -n), Ex::Un(Un::Plus, a) | Ex::Collate(a, _) => ordinal(a), _ => None } }
fn split(e: &Expr, out: &mut Vec<Expr>) { if never(e) { return out.push(Expr { k: Ex::Lit(Int(0)), at: e.at }) } if let Ex::Bin(Op::And, a, b) = &e.k { split(a, out); split(b, out) } else { out.push(e.clone()) } }
pub fn walk(x: &X, f: &mut dyn FnMut(&X)) {
    f(x);
    match x {
        X::Lit(_) | X::Reg(_) | X::Bind(_) | X::Sub(..) | X::Exists(_) | X::Raise(..) => {}
        X::Un(_, a) | X::Truth(a, ..) | X::Null(_, a) | X::Cast(a, _) => walk(a, f),
        X::Bin(_, a, b) | X::Cmp(_, a, b, ..) | X::And(a, b) | X::Or(a, b) => { walk(a, f); walk(b, f) }
        X::In(_, a, v, ..) => { walk(a, f); v.iter().for_each(|x| walk(x, f)) }
        X::InSel(_, v, ..) | X::Fn(_, v, ..) | X::Row(v) | X::Coalesce(v) => v.iter().for_each(|x| walk(x, f)),
        X::Case(a, v, e) => { if let Some(a) = a { walk(&a.0, f) } for (x, y) in v { walk(x, f); walk(y, f) } if let Some(e) = e { walk(e, f) } }
        X::CmpRow(_, a, b, _) => a.iter().chain(b).for_each(|x| walk(x, f)),
    }
}
/// Every register an expression reads, also inside its queries.
pub fn reads(x: &X, f: &mut dyn FnMut(usize)) { walk(x, &mut |x| match x { X::Reg(r) => f(*r), X::Sub(s, _) | X::Exists(s) | X::InSel(_, _, s, _) => s.outer.iter().for_each(|r| f(*r)), _ => {} }) }
/// Is it NULL if all of these registers are?
fn nullish(x: &X, r: &std::ops::Range<usize>) -> bool {
    match x {
        X::Reg(k) => r.contains(k),
        X::Un(_, a) | X::Cast(a, _) => nullish(a, r),
        X::Bin(_, a, b) => nullish(a, r) || nullish(b, r),
        X::Cmp(op, a, b, ..) if !matches!(op, Op::Is | Op::IsNot) => nullish(a, r) || nullish(b, r),
        X::And(a, b) | X::Or(a, b) => nullish(a, r) && nullish(b, r),
        X::In(_, a, v, ..) => !v.is_empty() && nullish(a, r),
        _ => false,
    }
}
/// The COLLATE in an expression that goes for all of it: the first one on the way down.
fn explicit(e: &Expr) -> Option<&str> {
    match &e.k {
        Ex::Collate(_, c) => Some(c),
        Ex::Cast(a, _) | Ex::Un(_, a) | Ex::Null(_, a) => explicit(a),
        Ex::Bin(_, a, b) => explicit(a).or_else(|| explicit(b)),
        Ex::Call(c) => c.args.iter().find_map(explicit),
        Ex::Case(a, v, z) => a.as_deref().and_then(explicit).or_else(|| v.iter().find_map(|(a, b)| explicit(a).or_else(|| explicit(b)))).or_else(|| z.as_deref().and_then(explicit)),
        Ex::In(_, a, Set::List(v)) => explicit(a).or_else(|| v.iter().find_map(explicit)),
        Ex::In(_, a, _) => explicit(a),
        Ex::Between(_, a, b, c) => explicit(a).or_else(|| explicit(b)).or_else(|| explicit(c)),
        Ex::Like(_, _, a, b, c) => explicit(b).or_else(|| explicit(a)).or_else(|| c.as_deref().and_then(explicit)),
        _ => None,
    }
}
/// Is it never true if all of these registers are NULL?
fn drops(x: &X, r: &std::ops::Range<usize>) -> bool { match x { X::And(a, b) => drops(a, r) || drops(b, r), X::Or(a, b) => drops(a, r) && drops(b, r), X::Null(true, a) => nullish(a, r), x => nullish(x, r) } }
/// Could it give another answer next time, or none at all?
pub fn shaky(x: &X) -> bool { let mut y = false; walk(x, &mut |x| match x { X::Fn(n, ..) => y |= !func::steady(n), X::Sub(s, _) | X::Exists(s) | X::InSel(_, _, s, _) => y |= !s.steady, X::Raise(..) => y = true, _ => {} }); y }

fn err<T>(m: impl Into<String>) -> Res<T> { fail(m) }

impl Level {
    pub fn fill_slots(&mut self) {
        let Source::Table(t) = &self.src else { return };
        let one = |c: usize| if c < self.width && self.need[c] && Some(c) != t.alias { (c, t.cols[c].aff == Aff::Real) } else { (usize::MAX, false) };
        self.slots = match &self.access { Access::Index { ix, covers: true, .. } if !t.clustered.as_ref().is_some_and(|c| Rc::ptr_eq(c, ix)) => ix.cols.iter().map(|(k, _)| match k { Key::Col(c) => one(*c), Key::Rowid => (self.width, false), Key::Expr(_) => (usize::MAX, false) }).collect(), _ => t.stored.iter().map(|c| one(*c)).collect() };
        while self.slots.last().is_some_and(|s| s.0 == usize::MAX) { self.slots.pop(); }
    }
}

/// Added to the number of a source: an ON condition of an inner join, or one of WHERE that has to
/// wait for a RIGHT JOIN.
const INNER: usize = 1 << 20;
const WAIT: usize = 1 << 30;

impl<'c> Planner<'c> {
    pub fn new(c: &'c mut Conn, sql: Rc<str>) -> Planner<'c> { Planner { c, regs: 0, ids: 0, ctes: vec![], views: 0, nest: 0, home: None, sql, far: false, finds: false, stuck: false, in_trigger: false, pure: false, cte_log: vec![], cte_hits: Default::default(), joins: vec![], fixed: false, lifted: HashMap::new(), exists: false, looked_at: vec![] } }
    pub fn take(&mut self, n: usize) -> usize { self.regs += n; self.regs - n }
    fn id(&mut self) -> usize { self.ids += 1; self.ids }

    // ---- names ----

    fn find(&mut self, n: &[String], s: &Scope) -> Res<Option<(X, Meta)>> {
        let (col, table, db) = match n { [c] => (c, None, None), [t, c] => (c, Some(t), None), [d, t, c] => (c, Some(t), Some(d)), _ => unreachable!() };
        let mut at = Some(s);
        while let Some(s) = at {
            let hit = |r: usize| { s.used.borrow_mut().insert(r); };
            if table.is_none() { if let Some((_, x, m)) = s.merged.iter().find(|m| same(&m.0, col)) { reads(x, &mut |r| hit(r)); return Ok(Some((x.clone(), *m))) } }
            let mut found: Option<(X, Meta)> = None;
            let mut twice = false;
            for src in &s.srcs {
                if table.is_some_and(|t| !same(t, &src.name)) || db.is_some_and(|d| src.db.as_ref().is_some_and(|x| !same(x, d))) { continue }
                for (i, c) in src.cols.iter().enumerate() {
                    if same(&c.name, col) && !(c.hide && table.is_none()) { if found.is_some() { twice = true } else { found = Some((X::Reg(src.base + i), Meta { aff: c.aff, coll: Some((c.coll, false)), json: false })) } }
                }
            }
            if found.is_none() && ["rowid", "oid", "_rowid_"].iter().any(|w| same(w, col)) {
                for src in s.srcs.iter().filter(|x| x.rowid && table.is_none_or(|t| same(t, &x.name))) { if found.is_some() { twice = true } else { found = Some((X::Reg(src.base + src.cols.len()), Meta { aff: Some(Aff::Integer), coll: None, json: false })) } }
            }
            if twice { return err(format!("ambiguous column name: {}", n.join("."))) }
            if let Some((X::Reg(r), m)) = found { hit(r); return Ok(Some((X::Reg(r), m))) }
            if table.is_none() {
                let a = s.aliases.borrow().iter().find(|a| same(&a.0, col)).map(|a| a.1.clone());
                if let Some(e) = a {
                    // not again inside itself
                    let keep = std::mem::take(&mut *s.aliases.borrow_mut());
                    let r = self.expr(&e, s);
                    *s.aliases.borrow_mut() = keep;
                    let r = r?;
                    return Ok(Some(r));
                }
            }
            at = s.up;
        }
        Ok(None)
    }

    // ---- expressions ----

    fn exprs(&mut self, v: &[Expr], s: &Scope) -> Res<Vec<X>> { v.iter().map(|e| self.expr(e, s).map(|x| x.0)).collect() }
    pub fn x(&mut self, e: &Expr, s: &Scope) -> Res<X> { let (x, _) = self.expr(e, s)?; if matches!(x, X::Row(_)) { return err("row value misused") } Ok(x) }
    fn joint(a: Meta, b: Meta) -> (Option<Aff>, Collation) {
        let aff = match (a.aff, b.aff) {
            (Some(x), Some(y)) => (x.is_num() || y.is_num()).then_some(Aff::Numeric),
            (Some(x), None) | (None, Some(x)) => match x { Aff::Blob => None, Aff::Text => Some(Aff::Text), _ => Some(Aff::Numeric) },
            _ => None,
        };
        let c = match (a.coll, b.coll) { (Some((c, true)), _) | (_, Some((c, true))) => c, (Some((c, _)), _) | (None, Some((c, _))) => c, _ => Collation::Binary };
        (aff, c)
    }
    fn width(x: &X) -> usize { match x { X::Row(v) => v.len(), X::Sub(s, _) => s.sel.names.len(), _ => 1 } }
    /// The parts of a row value.
    /// A query in an expression has one column.
    fn single(&self, x: &X) -> Res<()> { if matches!(x, X::Sub(..)) && Self::width(x) > 1 { err(format!("sub-select returns {} columns - expected 1", Self::width(x))) } else { Ok(()) } }
    fn parts(&self, x: X, m: Meta) -> Vec<(X, Meta)> { match x { X::Row(v) => v.into_iter().map(|x| (x, m)).collect(), X::Sub(s, _) if s.sel.names.len() > 1 => (0..s.sel.names.len()).map(|i| (X::Sub(s.clone(), i), s.sel.meta[i])).collect(), x => vec![(x, m)] } }
    fn row_of(&mut self, e: &Expr, s: &Scope) -> Res<Vec<(X, Meta)>> { if let Ex::Row(v) = &e.k { return v.iter().map(|e| self.expr(e, s)).collect() } let (x, m) = self.wide(e, s)?; Ok(self.parts(x, m)) }

    /// An expression with one value.
    pub fn expr(&mut self, e: &Expr, s: &Scope) -> Res<(X, Meta)> { let r = self.wide(e, s)?; self.single(&r.0)?; Ok(r) }
    /// An expression that may be a query with several columns.
    fn wide(&mut self, e: &Expr, s: &Scope) -> Res<(X, Meta)> {
        let (x, mut m) = self.expr_(e, s)?;
        if matches!(e.k, Ex::Cast(..) | Ex::Un(..) | Ex::Null(..) | Ex::Bin(..) | Ex::Call(_) | Ex::Case(..) | Ex::In(..) | Ex::Between(..) | Ex::Like(..)) && !matches!(e.k, Ex::Bin(Op::And | Op::Or, ..)) { if let Some(c) = explicit(e) { match collation(c) { Ok(c) => m.coll = Some((c, true)), e => { m.coll = None; let _ = e; } } } }
        // one that does not exist matters once something is compared with it
        let sides: [Option<&Expr>; 2] = match &e.k { Ex::Bin(Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is | Op::IsNot, a, b) => [Some(a), Some(b)], Ex::Between(_, a, b, _) => [Some(a), Some(b)], Ex::In(_, a, _) => [Some(a), None], _ => [None, None] };
        if let Some(c) = sides.into_iter().flatten().find_map(explicit) { collation(c)?; }
        Ok((x, m))
    }
    fn expr_(&mut self, e: &Expr, s: &Scope) -> Res<(X, Meta)> {
        let b = Box::new;
        Ok(match &e.k {
            Ex::Lit(c) => (X::Lit(c.clone()), PLAIN),
            Ex::Id(n, dq) => match self.find(n, s)? {
                Some(x) => x,
                None => {
                    if n.len() == 1 && !dq { if same(&n[0], "true") { return Ok((X::Lit(Int(1)), PLAIN)) } if same(&n[0], "false") { return Ok((X::Lit(Int(0)), PLAIN)) } }
                    // a name in double quotes that is no column is a string
                    if *dq { return Ok((X::Lit(Text(n[0].as_bytes().into())), PLAIN)) }
                    return err(format!("no such column: {}", n.join(".")));
                }
            },
            Ex::Bind(i) => { if self.pure { return err("parameters prohibited in views and triggers") } (X::Bind(*i), PLAIN) }
            Ex::Un(u, a) => { let (x, m) = self.expr(a, s)?; if matches!(x, X::Row(_)) { return err("row value misused") } match (u, &x) { (Un::Plus, _) => (X::Un(Un::Plus, b(x)), Meta { aff: None, ..m }), (Un::Neg, X::Lit(Int(i))) if *i != i64::MIN => (X::Lit(Int(-i)), PLAIN), (Un::Neg, X::Lit(Real(f))) => (X::Lit(Real(-f)), PLAIN), _ => (X::Un(*u, b(x)), PLAIN) } }
            Ex::Collate(a, c) => { let (x, m) = self.expr(a, s)?; (x, Meta { coll: collation(c).ok().map(|c| (c, true)), ..m }) }
            Ex::Cast(a, t) => { let x = self.x(a, s)?; (X::Cast(b(x), t.clone()), Meta { aff: Some(Aff::of(t)), ..PLAIN }) }
            Ex::Null(not, a) => { let x = self.expr(a, s)?.0; if matches!(x, X::Row(_)) { return err("row value misused") } (X::Null(*not, b(x)), PLAIN) }
            Ex::Bin(Op::And, ..) if never(e) => (X::Lit(Int(0)), PLAIN),
            Ex::Bin(op @ (Op::And | Op::Or), l, r) => { let (l, r) = (self.x(l, s)?, self.x(r, s)?);
                // the side without a query goes first
                let asks = |x: &X| { let mut y = false; walk(x, &mut |x| y |= matches!(x, X::Sub(..) | X::Exists(_) | X::InSel(..))); y };
                let (l, r) = if !self.sql.is_empty() && asks(&l) && !asks(&r) { (r, l) } else { (l, r) };
                (if *op == Op::And { X::And(b(l), b(r)) } else { X::Or(b(l), b(r)) }, PLAIN) }
            Ex::Bin(op @ (Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is | Op::IsNot), l, r) => {
                if let (Op::Is | Op::IsNot, Ex::Id(n, false)) = (op, &r.k) { if n.len() == 1 && (same(&n[0], "true") || same(&n[0], "false")) && self.find(n, s)?.is_none() { return Ok((X::Truth(b(self.x(l, s)?), same(&n[0], "true"), *op == Op::IsNot), PLAIN)) } }
                let (l, r) = (self.row_of(l, s)?, self.row_of(r, s)?);
                if l.len() != r.len() { return err("row value misused") }
                if l.len() == 1 { let ((x, m), (y, n)) = (l.into_iter().next().expect("one"), r.into_iter().next().expect("one")); let (a, c) = Self::joint(m, n); return Ok((X::Cmp(*op, b(x), b(y), a, c), PLAIN)) }
                let how = l.iter().zip(&r).map(|(x, y)| Self::joint(x.1, y.1)).collect();
                (X::CmpRow(*op, l.into_iter().map(|x| x.0).collect(), r.into_iter().map(|x| x.0).collect(), how), PLAIN)
            }
            Ex::Bin(op @ (Op::Arrow | Op::Arrow2), l, r) => { let (x, m) = self.expr(l, s)?; let y = self.x(r, s)?; for x in [&x, &y] { self.single(x)? } (X::Fn(if *op == Op::Arrow { "->" } else { "->>" }, vec![x, y], vec![m.json, false], Collation::Binary), Meta { json: *op == Op::Arrow, ..PLAIN }) }
            Ex::Bin(op, l, r) => { let ((x, m), (y, n)) = (self.expr(l, s)?, self.expr(r, s)?); if matches!(x, X::Row(_)) || matches!(y, X::Row(_)) { return err("row value misused") } for x in [&x, &y] { self.single(x)? } (X::Bin(*op, b(x), b(y)), Meta { coll: match (m.coll, n.coll) { (Some((c, true)), _) | (_, Some((c, true))) => Some((c, true)), _ => None }, ..PLAIN }) }
            Ex::Like(not, name, l, r, esc) => {
                if esc.is_some() && name != "LIKE" { return err(format!("wrong number of arguments to function {name}()")) }
                let name = match &name[..] { "LIKE" => "like", "GLOB" => "glob", n => return err(format!("no such function: {n}")) };
                let mut a = vec![self.x(r, s)?, self.x(l, s)?];
                if let Some(e) = esc { a.push(self.x(e, s)?) }
                let x = X::Fn(name, a, vec![], Collation::Binary);
                (if *not { X::Un(Un::Not, b(x)) } else { x }, PLAIN)
            }
            Ex::Between(not, a, lo, hi) => {
                let (mut v, l, h) = (self.row_of(a, s)?, self.row_of(lo, s)?, self.row_of(hi, s)?);
                if v.len() != l.len() || v.len() != h.len() { return err("row value misused") }
                let cmp = |op, v: &[(X, Meta)], w: Vec<(X, Meta)>| { let how: Vec<_> = v.iter().zip(&w).map(|(x, y)| Self::joint(x.1, y.1)).collect(); if v.len() == 1 { X::Cmp(op, b(v[0].0.clone()), b(w.into_iter().next().expect("one").0), how[0].0, how[0].1) } else { X::CmpRow(op, v.iter().map(|x| x.0.clone()).collect(), w.into_iter().map(|x| x.0).collect(), how) } };
                // anything long, or that could change, is worked out once
                let mut held = None;
                if let [(x, _)] = &mut v[..] {
                    let mut n = 0;
                    walk(x, &mut |_| n += 1);
                    if n > 8 || shaky(x) { let r = self.take(1); held = Some(Box::new((std::mem::replace(x, X::Reg(r)), r))) }
                }
                let x = X::And(b(cmp(Op::Ge, &v, l)), b(cmp(Op::Le, &v, h)));
                let x = if held.is_some() { X::Case(held, vec![], Some(b(x))) } else { x };
                (if *not { X::Un(Un::Not, b(x)) } else { x }, PLAIN)
            }
            Ex::In(not, a, set) => {
                // not even the left side matters
                if matches!(set, Set::List(v) if v.is_empty()) { return Ok((X::Lit(Int(*not as i64)), PLAIN)) }
                let l = self.row_of(a, s)?;
                match set {
                    Set::List(v) => {
                        if l.len() > 1 {
                            // rows in a list: compare with each
                            let mut x = X::Lit(Int(0));
                            for e in v { let r = self.row_of(e, s)?; if r.len() != l.len() { return err("row value misused") } let how = l.iter().zip(&r).map(|(x, y)| Self::joint(x.1, y.1)).collect(); x = X::Or(b(x), b(X::CmpRow(Op::Eq, l.iter().map(|x| x.0.clone()).collect(), r.into_iter().map(|x| x.0).collect(), how))) }
                            return Ok((if *not { X::Un(Un::Not, b(x)) } else { x }, PLAIN));
                        }
                        let (x, m) = l.into_iter().next().expect("one");
                        let aff = match m.aff { Some(Aff::Blob) | None => None, Some(Aff::Text) => Some(Aff::Text), _ => Some(Aff::Numeric) };
                        (X::In(*not, b(x), v.iter().map(|e| self.x(e, s)).collect::<Res<_>>()?, aff, m.coll.map_or(Collation::Binary, |c| c.0)), PLAIN)
                    }
                    Set::Query(_) | Set::Table(..) => {
                        let own;
                        let q = match set { Set::Query(q) => q, Set::Table(db, n, args) => { own = Rc::new(Select { first: Core::Query(Box::new(Query { distinct: false, cols: vec![Out::Star], from: Some(From::Table { db: db.clone(), name: n.clone(), args: args.clone(), alias: None, hint: Hint::None }), filter: None, group: vec![], having: None, windows: vec![] })), ..Select::default() }); &own } _ => unreachable!() };
                        let q = self.sub(q, s)?;
                        if q.sel.names.len() != l.len() { return err(format!("sub-select returns {} columns - expected {}", q.sel.names.len(), l.len())) }
                        let how = l.iter().zip(&q.sel.meta).map(|(x, y)| { let (a, _) = Self::joint(x.1, *y); (a, x.1.coll.or(None).map_or(Collation::Binary, |c| c.0)) }).collect();
                        (X::InSel(*not, l.into_iter().map(|x| x.0).collect(), q, how), PLAIN)
                    }
                }
            }
            Ex::Case(a, v, other) => {
                if let Some(Expr { k: Ex::Row(l), .. }) = a.as_deref() {
                    // rows are compared as if each WHEN said so
                    let base = a.as_deref().expect("checked");
                    let mut arms = vec![];
                    for (c, r) in v { if !matches!(&c.k, Ex::Row(r) if r.len() == l.len()) { return err("row value misused") } arms.push((self.x(&Expr { at: c.at, k: Ex::Bin(Op::Eq, Box::new(base.clone()), Box::new(c.clone())) }, s)?, self.x(r, s)?)) }
                    return Ok((X::Case(None, arms, other.as_ref().map(|e| self.x(e, s)).transpose()?.map(b)), PLAIN));
                }
                let mut base = a.as_ref().map(|a| self.expr(a, s)).transpose()?;
                let mut held = None;
                if let Some((x, _)) = &mut base { if shaky(x) { let r = self.take(1); held = Some(Box::new((std::mem::replace(x, X::Reg(r)), r))) } }
                let mut arms = vec![];
                for (c, r) in v {
                    let (x, m) = self.expr(c, s)?;
                    // each WHEN is its own comparison
                    let x = match &base { Some((l, n)) => { let (aff, coll) = Self::joint(*n, m); X::Cmp(Op::Eq, b(l.clone()), b(x), aff, coll) } None => x };
                    arms.push((x, self.x(r, s)?));
                }
                (X::Case(held, arms, other.as_ref().map(|e| self.x(e, s)).transpose()?.map(b)), PLAIN)
            }
            Ex::Sub(q) => { let q = self.sub(q, s)?; let m = q.sel.meta[0]; (X::Sub(q, 0), Meta { json: false, coll: None, ..m }) }
            Ex::Exists(q) => { let was = std::mem::replace(&mut self.exists, true); let q = self.sub(q, s); self.exists = was; (X::Exists(q?), PLAIN) }
            Ex::Row(v) => (X::Row(self.exprs(v, s)?), PLAIN),
            Ex::Raise(..) if !self.in_trigger => return err("RAISE() may only be used within a trigger-program"),
            Ex::Raise(k, m) => (X::Raise(*k, m.as_ref().map(|m| self.x(m, s)).transpose()?.map(b)), PLAIN),
            Ex::Call(c) => return self.call(c, s),
        })
    }
    fn terms(&mut self, v: &[Term], s: &Scope) -> Res<Vec<(X, bool, bool, Collation)>> { v.iter().map(|t| { let (x, m) = self.expr(&t.e, s)?; Ok((x, t.desc, t.nulls.unwrap_or(!t.desc), m.coll.map_or(Collation::Binary, |c| c.0))) }).collect() }
    fn call(&mut self, c: &Call, s: &Scope) -> Res<(X, Meta)> {
        const WINDOWS: [&str; 11] = ["row_number", "rank", "dense_rank", "percent_rank", "cume_dist", "ntile", "lag", "lead", "first_value", "last_value", "nth_value"];
        let agg = func::aggregate(&c.name, c.args.len(), c.star);
        if let Some(over) = &c.over {
            if !s.win_ok.get() { return err(format!("misuse of window function {}()", c.name)) }
            let mut w = match over { Over::Name(n) => Window { base: Some(n.clone()), ..Window::default() }, Over::Window(w) => w.clone() };
            while let Some(n) = w.base.take() {
                let Some((_, d)) = s.windows.iter().find(|x| same(&x.0, &n)).cloned() else { return err(format!("no such window: {n}")) };
                if w.partition.is_empty() { w.partition = d.partition }
                if w.order.is_empty() { w.order = d.order }
                if w.frame.is_none() { w.frame = d.frame }
                w.base = d.base;
            }
            let kind = match agg { Some(Ok(a)) => Some(a), _ if WINDOWS.contains(&&c.name[..]) => None, Some(Err(())) => return err(format!("wrong number of arguments to function {}()", c.name)), None => return err(if func::known(&c.name).is_some() { format!("{}() may not be used as a window function", c.name) } else { format!("no such function: {}", c.name) }) };
            if kind.is_none() && !match &c.name[..] { "ntile" | "first_value" | "last_value" => c.args.len() == 1, "nth_value" => c.args.len() == 2, "lag" | "lead" => (1..=3).contains(&c.args.len()), _ => c.args.is_empty() } { return err(format!("wrong number of arguments to function {}()", c.name)) }
            if c.distinct { return err("DISTINCT is not supported for window functions") }
            if c.filter.is_some() && kind.is_none() { return err("FILTER clause may only be used with aggregate window functions") }
            s.win_ok.set(false);
            let r = (|| -> Res<Win> {
                let args = c.args.iter().map(|e| self.expr(e, s)).collect::<Res<Vec<_>>>()?;
                let partition = w.partition.iter().map(|e| self.expr(e, s).map(|(x, m)| (x, m.coll.map_or(Collation::Binary, |c| c.0)))).collect::<Res<_>>()?;
                let order = self.terms(&w.order, s)?;
                let f = w.frame.clone().unwrap_or(Frame { unit: Unit::Range, from: Bound::Start, to: Bound::Current, exclude: Exclude::None });
                // these ignore the frame
                let f = if WINDOWS[..8].contains(&&c.name[..]) { Frame { unit: Unit::Rows, from: Bound::Start, to: Bound::End, exclude: Exclude::None } } else { f };
                if f.unit == Unit::Range && order.len() != 1 && (matches!(f.from, Bound::Before(_) | Bound::After(_)) || matches!(f.to, Bound::Before(_) | Bound::After(_))) { return err("RANGE with offset PRECEDING/FOLLOWING requires one ORDER BY expression") }
                // SQLite looks for a constant before it knows what functions are, and takes anything else for NULL
                let mut fixed = |e: &Expr| -> Res<X> { let x = self.x(e, s)?; let mut y = true; walk(&x, &mut |x| y &= !matches!(x, X::Reg(_) | X::Sub(..) | X::Exists(_) | X::InSel(..)) && !matches!(x, X::Fn(n, ..) if !n.starts_with('\0'))); Ok(if y { x } else { X::Lit(Null) }) };
                let mut end = |b: Bound| -> Res<End> { Ok(match b { Bound::Start => End::Start, Bound::End => End::End, Bound::Current => End::Current, Bound::Before(e) => End::Before(fixed(&e)?), Bound::After(e) => End::After(fixed(&e)?) }) };
                let (from, to) = (end(f.from)?, end(f.to)?);
                let filter = c.filter.as_ref().map(|e| self.x(e, s)).transpose()?;
                Ok(Win { name: c.name.clone(), agg: kind, json: args.iter().map(|a| a.1.json).collect(), coll: args.first().and_then(|a| a.1.coll).map_or(Collation::Binary, |c| c.0), args: args.into_iter().map(|a| a.0).collect(), filter, partition, order, unit: f.unit, from, to, exclude: f.exclude, reg: self.take(1) })
            })();
            s.win_ok.set(true);
            let w = r?;
            let reg = w.reg;
            s.wins.borrow_mut().push(w);
            return Ok((X::Reg(reg), Meta { json: func_json(&c.name), ..PLAIN }));
        }
        if let Some(a) = agg {
            let Ok(kind) = a else { return err(format!("wrong number of arguments to function {}()", c.name)) };
            if !s.agg_ok.get() {
                // it may belong to an enclosing query
                return err(format!("misuse of aggregate{}: {}()", if s.win_ok.get() { "" } else { " function" }, c.name));
            }
            if c.distinct && c.args.len() != 1 { return err("DISTINCT aggregates must have exactly one argument") }
            let key = format!("{:?}{:?}{:?}{}{:?}{:?}", kind, c.distinct, c.star, c.name, c.args.iter().map(strip).collect::<Vec<_>>(), (c.filter.as_ref().map(strip), c.order.iter().map(|o| (strip(&o.e), o.desc, o.nulls)).collect::<Vec<_>>()));
            if let Some(a) = s.aggs.borrow().iter().find(|a| a.key == key) { return Ok((X::Reg(a.reg), Meta { json: func_json(&c.name), ..PLAIN })) }
            let win = s.win_ok.replace(false);
            s.agg_ok.set(false);
            let mut before = vec![];
            let mut at = Some(s);
            while let Some(x) = at { before.push(x.used.borrow().clone()); at = x.up }
            let r = (|| -> Res<AggPlan> {
                let args = c.args.iter().map(|e| self.expr(e, s)).collect::<Res<Vec<_>>>()?;
                let order = self.terms(&c.order, s)?;
                let filter = c.filter.as_ref().map(|e| self.x(e, s)).transpose()?;
                Ok(AggPlan { kind, distinct: c.distinct, json: args.iter().map(|a| a.1.json).collect(), coll: args.first().and_then(|a| a.1.coll).map_or(Collation::Binary, |c| c.0), args: args.into_iter().enumerate().map(|(i, (mut x, _))| { if i == matches!(kind, Agg::JsonObject) as usize && matches!(kind, Agg::JsonArray | Agg::JsonObject) { as_json(&mut x) } x }).collect(), filter, order, reg: self.take(1), key })
            })();
            s.agg_ok.set(true);
            s.win_ok.set(win);
            let a = r?;
            if a.args.iter().any(|a| matches!(a, X::Row(_))) { return err("row value misused") }
            // it belongs to the innermost query whose columns it reads
            let mut regs = BTreeSet::new();
            a.args.iter().chain(&a.filter).chain(a.order.iter().map(|o| &o.0)).for_each(|x| reads(x, &mut |r| { regs.insert(r); }));
            let (mut own, mut up) = (s, 0);
            if !regs.is_empty() {
                let (mut at, mut i) = (Some(s), 0);
                while let Some(x) = at { if x.srcs.iter().any(|y| regs.range(y.base..=y.base + y.cols.len()).next().is_some()) { (own, up) = (x, i); break } at = x.up; i += 1 }
            }
            if !own.agg_ok.get() { return err(format!("misuse of aggregate: {}()", c.name)) }
            // what only the aggregate reads need not be kept for after the grouping
            *own.used.borrow_mut() = before.swap_remove(up);
            let m = Meta { json: func_json(&c.name), ..PLAIN };
            if up > 0 {
                if let Some(x) = own.aggs.borrow().iter().find(|x| x.key == a.key) { return Ok((X::Reg(x.reg), m)) }
                self.lifted.insert(a.reg, own.srcs[0].base);
            }
            let reg = a.reg;
            own.aggs.borrow_mut().push(a);
            return Ok((X::Reg(reg), m));
        }
        if c.filter.is_some() { return err(format!("FILTER may not be used with non-aggregate {}()", c.name)) }
        if !c.order.is_empty() { return err(format!("ORDER BY may not be used with non-aggregate {}()", c.name)) }
        if WINDOWS.contains(&&c.name[..]) { return err(format!("misuse of window function {}()", c.name)) }
        let Some((lo, hi)) = func::known(&c.name) else { return err(format!("no such function: {}", c.name)) };
        if c.args.len() < lo || c.args.len() > hi { return err(format!("wrong number of arguments to function {}()", c.name)) }
        let a = c.args.iter().map(|e| self.expr(e, s)).collect::<Res<Vec<_>>>()?;
        if a.iter().any(|a| matches!(a.0, X::Row(_))) { return err("row value misused") }
        let json: Vec<bool> = a.iter().map(|a| a.1.json).collect();
        let coll = a.iter().find_map(|a| a.1.coll).map_or(Collation::Binary, |c| c.0);
        let first = a.first().map(|a| a.1);
        let mut v: Vec<X> = a.into_iter().map(|a| a.0).collect();
        let m = Meta { json: func_json(&c.name), ..PLAIN };
        Ok(match &c.name[..] {
            "coalesce" | "ifnull" => (X::Coalesce(v), m),
            "iif" | "if" => { let other = if v.len() % 2 > 0 { v.pop().map(Box::new) } else { None }; let mut it = v.into_iter(); let mut arms = vec![]; while let (Some(c), Some(r)) = (it.next(), it.next()) { arms.push((c, r)) } (X::Case(None, arms, other), m) }
            "likely" | "unlikely" | "likelihood" => (v.swap_remove(0), first.unwrap_or(PLAIN)),
            n => { if matches!(n, "json_array" | "json_object" | "json_quote" | "json_set" | "json_insert" | "json_replace") { v.iter_mut().enumerate().filter(|(i, _)| match n { "json_array" | "json_quote" => true, "json_object" => i % 2 > 0, _ => *i > 0 && i % 2 == 0 }).for_each(|(_, x)| as_json(x)) } let n = *FNS.lock().expect("no panic while it is held").entry(n.to_string()).or_insert_with(|| Box::leak(n.to_string().into_boxed_str())); (X::Fn(n, v, json, coll), m) }
        })
    }

    // ---- queries ----

    /// A query inside an expression or FROM.
    pub fn sub(&mut self, q: &Select, s: &Scope) -> Res<Rc<Sub>> {
        let from = self.regs;
        let sel = self.select(q, Some(s))?;
        Ok(Rc::new(self.as_sub(sel, from)))
    }
    fn as_sub(&mut self, sel: Sel, from: usize) -> Sub {
        // registers made before it are somebody else's
        let (mut outer, mut steady) = (BTreeSet::new(), true);
        sel_reads(&sel, &mut |r| if r < from || self.lifted.get(&r).is_some_and(|b| *b < from) { outer.insert(r); }, &mut steady);
        Sub { id: self.id(), sel, outer: outer.into_iter().collect(), steady }
    }
    pub fn select(&mut self, q: &Select, up: Option<&Scope>) -> Res<Sel> {
        let ctes = self.ctes.len();
        for c in &q.with { if q.with.iter().filter(|d| same(&d.name, &c.name)).count() > 1 { return err(format!("duplicate WITH table name: {}", c.name)) } self.ctes.push(CteName { name: c.name.clone(), state: CteState::Todo(c.clone(), ctes) }) }
        self.nest += 1;
        let r = if self.nest > 1000 { err("VIEWs and/or subqueries nested too deep") } else if self.nest > 8 && !stack::is_big() { self.far = true; stack::big(|| self.select_in(q, up)) } else { self.select_in(q, up) };
        self.nest -= 1;
        self.ctes.truncate(ctes);
        r
    }
    fn select_in(&mut self, q: &Select, up: Option<&Scope>) -> Res<Sel> {
        let empty = Scope::default();
        let lim = Scope { up, ..Scope::default() };
        let _ = &empty;
        let single = q.rest.is_empty();
        let (mut first, names, metas, sorts) = self.core(&q.first, up, if single { &q.order } else { &[] }, q.limit.is_some())?;
        let limit = q.limit.as_ref().map(|e| self.x(e, &lim)).transpose()?;
        let offset = q.offset.as_ref().map(|e| self.x(e, &lim)).transpose()?;
        if single {
            if first.sorted { return Ok(Sel { names, meta: metas, body: Body::Core(Box::new(first)), order: vec![], limit, offset }) }
            if let (Some(v), true) = (&mut first.values, sorts.is_empty()) { let v = std::mem::take(v); return Ok(Sel { names, meta: metas, body: Body::Values(v), order: vec![], limit, offset }) }
            return Ok(Sel { names, meta: metas, body: Body::Core(Box::new(first)), order: sorts, limit, offset });
        }
        let mut rest = vec![];
        let (mut metas, mut all_names) = (metas, vec![names.clone()]);
        for (op, c) in &q.rest {
            let (p, n, m, _) = self.core(c, up, &[], false)?;
            if n.len() != names.len() { return err(format!("SELECTs to the left and right of {} do not have the same number of result columns", match op { Compound::Union => "UNION", Compound::UnionAll => "UNION ALL", Compound::Except => "EXCEPT", Compound::Intersect => "INTERSECT" })) }
            for (a, b) in metas.iter_mut().zip(&m) { if a.coll.is_none() { a.coll = b.coll } if a.aff != b.aff { a.aff = a.aff.or(b.aff) } }
            all_names.push(n);
            rest.push((*op, p));
        }
        let mut order = vec![];
        for (i, t) in q.order.iter().enumerate() {
            let (mut e, mut coll) = (&t.e, None);
            while let Ex::Collate(x, c) = &e.k { coll = Some(collation(c)?); e = x }
            let at = match &e.k {
                _ if ordinal(e).is_some() => { let n = &ordinal(e).expect("checked"); if *n < 1 || *n as usize > names.len() { return err(format!("{} ORDER BY term out of range - should be between 1 and {}", nth(i + 1), names.len())) } Some(*n as usize - 1) }
                Ex::Id(n, _) => all_names.iter().find_map(|v| v.iter().position(|x| same(x, &n[n.len() - 1]))),
                _ => None,
            }.or_else(|| std::iter::once(&q.first).chain(q.rest.iter().map(|r| &r.1)).find_map(|c| if let Core::Query(c) = c { c.cols.iter().position(|o| matches!(o, Out::Expr(x, _) if strip(x) == strip(e))) } else { None }));
            let Some(at) = at else { return err(format!("{} ORDER BY term does not match any column in the result set", nth(i + 1))) };
            order.push(Sort { x: at, desc: t.desc, first: t.nulls.unwrap_or(!t.desc), coll: coll.or(metas[at].coll.map(|c| c.0)).unwrap_or(Collation::Binary) });
        }
        first.colls = metas.iter().map(|m| m.coll.map_or(Collation::Binary, |c| c.0)).collect();
        Ok(Sel { names, meta: metas, body: Body::Compound(Box::new(first), rest), order, limit, offset })
    }
    /// Plans a WITH query when it is first used.
    fn cte(&mut self, i: usize) -> Res<(usize, Vec<String>, Vec<Meta>)> {
        match self.ctes[i].state.clone() {
            CteState::Ready(p, m) => Ok((p.id, p.names.clone(), m)),
            CteState::Open(id, names) => { let m = vec![PLAIN; names.len()]; self.cte_hits.insert(id); if names.is_empty() { return err(format!("circular reference: {}", self.ctes[i].name)) } Ok((id, names, m)) }
            CteState::Todo(c, base) => {
                let id = self.id();
                // it sees the WITH queries beside it
                let _ = base;
                let name = |names: Vec<String>, c: &Cte| -> Res<Vec<String>> { if c.cols.is_empty() { Ok(names) } else if c.cols.len() != names.len() { err(format!("table {} has {} values for {} columns", c.name, names.len(), c.cols.len())) } else { Ok(c.cols.clone()) } };
                let q = c.q.clone();
                self.ctes[i].state = CteState::Open(id, vec![]);
                let recursive = !q.rest.is_empty() && mentions(&q, &c.name);
                let (names, meta, plan);
                if !recursive {
                    let from = self.regs;
                    let sel = self.select(&q, None)?;
                    (names, meta) = (name(sel.names.clone(), &c)?, sel.meta.clone());
                    let sub = Rc::new(self.as_sub(sel, from));
                    plan = CtePlan { id, first: vec![(Compound::UnionAll, Core_ { levels: vec![], out: vec![], values: None, ..Core_::default() })], step: vec![], names: names.clone(), order: vec![], limit: None, offset: None, colls: vec![] };
                    let p = CtePlan { first: vec![(Compound::UnionAll, whole(sub, names.len(), self))], ..plan };
                    let p = Rc::new(p);
                    self.ctes[i].state = CteState::Ready(p.clone(), meta.clone());
                    self.cte_log.push(p);
                    return Ok((id, names, meta));
                }
                let depth = self.ctes.len();
                for w in &q.with { self.ctes.push(CteName { name: w.name.clone(), state: CteState::Todo(w.clone(), depth) }) }
                let (mut a, mut b) = (vec![], vec![]);
                let (p, n, m, _) = self.core(&q.first, None, &[], false)?;
                a.push((Compound::UnionAll, p));
                names = name(n, &c)?;
                let mut meta_ = m;
                self.ctes[i].state = CteState::Open(id, names.clone());
                for (op, q2) in &q.rest {
                    self.cte_hits.remove(&id);
                    let (p, n, m, _) = self.core(q2, None, &[], false)?;
                    if n.len() != names.len() { return err("SELECTs to the left and right of UNION ALL do not have the same number of result columns") }
                    for (x, y) in meta_.iter_mut().zip(&m) { if x.coll.is_none() { x.coll = y.coll } }
                    if self.cte_hits.remove(&id) { if !matches!(op, Compound::Union | Compound::UnionAll) { return err(format!("circular reference: {}", c.name)) } b.push((*op, p)) } else { if !b.is_empty() { return err(format!("circular reference: {}", c.name)) } a.push((*op, p)) }
                }
                let none = Scope::default();
                let (limit, offset) = (q.limit.as_ref().map(|e| self.x(e, &none)).transpose()?, q.offset.as_ref().map(|e| self.x(e, &none)).transpose()?);
                let order = q.order.iter().map(|t| { let at = match &t.e.k { Ex::Lit(Int(n)) => Some(*n as usize - 1), Ex::Id(n, _) => names.iter().position(|x| same(x, &n[0])), _ => None }.filter(|i| *i < names.len()); at.map_or_else(|| err("1st ORDER BY term does not match any column in the result set"), |x| Ok(Sort { x, desc: t.desc, first: t.nulls.unwrap_or(!t.desc), coll: Collation::Binary })) }).collect::<Res<_>>()?;
                self.ctes.truncate(depth);
                plan = CtePlan { id, first: a, step: b, names: names.clone(), order, limit, offset, colls: meta_.iter().map(|m| m.coll.map_or(Collation::Binary, |c| c.0)).collect() };
                meta = meta_;
                let p = Rc::new(plan);
                self.ctes[i].state = CteState::Ready(p.clone(), meta.clone());
                self.cte_log.push(p);
                Ok((id, names, meta))
            }
        }
    }

    /// An expression as it was written, which goes on to the next word: a comment after it is part of its name.
    fn words(&self, (a, b): (usize, usize)) -> String {
        let (Some(s), Some(mut t)) = (self.sql.get(a..b), self.sql.get(b..)) else { return String::new() };
        let from = t.len();
        loop {
            t = t.trim_start();
            if t.starts_with("--") { t = t.find('\n').map_or("", |i| &t[i..]) } else if t.starts_with("/*") { t = t[2..].find("*/").map_or("", |i| &t[i + 4..]) } else { break }
        }
        if t.len() == from { s.trim().into() } else { self.sql[a..b + from - t.len()].trim().into() }
    }
    /// Adds the sources of a FROM to a scope, with their conditions.
    #[allow(clippy::type_complexity)]
    fn from(&mut self, f: &From, s: &mut Scope, levels: &mut Vec<Level>, conds: &mut Vec<(Expr, Option<usize>)>) -> Res<()> {
        match f {
            From::Table { db, name, args, alias, hint } => {
                let shown = alias.clone().unwrap_or(name.clone());
                if db.is_none() && args.is_none() {
                    if let Some(i) = self.ctes.iter().rposition(|c| same(&c.name, name) && !matches!(&c.state, CteState::Open(_, v) if v.is_empty() && false)) {
                        let (id, names, meta) = self.cte(i)?;
                        let base = self.take(names.len() + 1);
                        s.srcs.push(Src { alias: None, name: shown, db: None, base, rowid: false, cols: names.iter().zip(&meta).map(|(n, m)| SCol { name: n.clone(), aff: m.aff, coll: m.coll.map_or(Collation::Binary, |c| c.0), hide: false, hidden: false }).collect() });
                        levels.push(self.level(Source::Cte(id), base, names.len()));
                        return Ok(());
                    }
                }
                let low = name.to_ascii_lowercase();
                if let Some(f) = ["json_each", "json_tree", "generate_series"].into_iter().find(|f| *f == low).or_else(|| super::pragma::table(&low)) {
                    let cols = super::pragma::columns(f);
                    let a = args.iter().flatten().map(|e| { let t = Scope { srcs: vec![], up: Some(s), ..Scope::default() }; self.x(e, &t) }).collect::<Res<Vec<_>>>()?;
                    let base = self.take(cols.len() + 1);
                    s.srcs.push(Src { alias: None, name: shown, db: None, base, rowid: true, cols: cols.iter().map(|(n, h)| SCol { name: n.to_string(), aff: None, coll: Collation::Binary, hide: false, hidden: *h }).collect() });
                    levels.push(self.level(Source::Func(f, a), base, cols.len()));
                    return Ok(());
                }
                if args.is_some() { return err(format!("'{name}' is not a function")) }
                let t = self.c.table(db.as_deref().or(self.home.map(|h| self.c.dbs[h].name.clone()).as_deref()), name)?;
                let dbn = self.c.dbs[t.db].name.clone();
                if let Some((cols, q)) = &t.view {
                    self.views += 1;
                    if self.views > 100 { return err(format!("view {} is circularly defined", t.name)) }
                    // the view's names mean what they did where it was made
                    let (ctes, home, pure) = (std::mem::take(&mut self.ctes), self.home.replace(t.db), std::mem::replace(&mut self.pure, true));
                    let (from, sql) = (self.regs, std::mem::replace(&mut self.sql, t.sql.as_str().into()));
                    let r = self.select(q, None);
                    self.sql = sql;
                    (self.ctes, self.home, self.pure) = (ctes, home, pure);
                    let sel = r?;
                    self.views -= 1;
                    if !cols.is_empty() && cols.len() != sel.names.len() { return err(format!("expected {} columns for '{}' but got {}", cols.len(), t.name, sel.names.len())) }
                    let names = if cols.is_empty() { sel.names.clone() } else { cols.clone() };
                    self.add_query(sel, from, names, shown, Some(dbn), s, levels);
                    return Ok(());
                }
                let base = self.take(t.cols.len() + 1);
                s.srcs.push(table_src(&t, base, shown, Some(dbn)));
                let mut l = self.table_level(&t, base)?;
                if let Hint::By(n) = hint { if !t.indexes.iter().any(|i| same(&i.name, n)) { return err(format!("no such index: {n}")) } }
                l.hint = hint.clone();
                levels.push(l);
            }
            From::Query(q, alias) => {
                let from = self.regs;
                // it may look further out, but not at its neighbours
                let up = s.up;
                let sel = self.select(q, up)?;
                let names = sel.names.clone();
                self.add_query(sel, from, names, alias.clone().unwrap_or_default(), None, s, levels);
            }
            From::Join(l, r, kind, on) => {
                let a = s.srcs.len();
                self.from(l, s, levels, conds)?;
                let b = s.srcs.len();
                let mark = conds.len();
                self.from(r, s, levels, conds)?;
                let outer = matches!(kind, Join::Left | Join::Right | Join::Full);
                // a join in parentheses on the right of an outer join matches or fails as a whole
                if outer && s.srcs.len() > b + 1 { return err("a join in parentheses after an outer join is not supported yet") }
                let me = levels.len() - 1;
                if matches!(kind, Join::Left | Join::Full) { levels[me].left = true }
                if matches!(kind, Join::Right | Join::Full) { levels[me].right = true }
                let _ = mark;
                let tag = Some(if outer { me } else { me + INNER });
                let names = match on {
                    On::Expr(e) => { let mut v = vec![]; split(e, &mut v); conds.extend(v.into_iter().map(|e| (e, tag))); vec![] }
                    On::Using(v) => v.clone(),
                    On::Natural => { let left: Vec<String> = s.srcs[a..b].iter().flat_map(|x| x.cols.iter().filter(|c| !c.hide && !c.hidden).map(|c| c.name.clone())).collect(); s.srcs[b..].iter().flat_map(|x| x.cols.iter().filter(|c| !c.hidden).map(|c| c.name.clone())).filter(|n| left.iter().any(|l| same(l, n))).collect() }
                    On::None => vec![],
                };
                for n in names {
                    let find = |v: &[Src], hidden: bool| v.iter().enumerate().find_map(|(i, x)| x.cols.iter().position(|c| same(&c.name, &n) && (hidden || !c.hide)).map(|k| (i, k)));
                    let (Some((i, k)), Some((j, m))) = (find(&s.srcs[a..b], false), find(&s.srcs[b..], true)) else { return err(format!("cannot join using column {n} - column not present in both tables")) };
                    let (i, j) = (i + a, j + b);
                    let (x, y) = (s.srcs[i].base + k, s.srcs[j].base + m);
                    s.srcs[j].cols[m].hide = true;
                    let meta = Meta { aff: s.srcs[i].cols[k].aff, coll: Some((s.srcs[i].cols[k].coll, false)), json: false };
                    let old = s.merged.iter().position(|z| same(&z.0, &n));
                    let left = old.map_or(X::Reg(x), |i| s.merged[i].1.clone());
                    if matches!(kind, Join::Right | Join::Full) { if let Some(i) = old { s.merged.remove(i); } let mut v = if let X::Coalesce(v) = left.clone() { v } else { vec![left.clone()] }; v.push(X::Reg(y)); s.merged.push((n.clone(), X::Coalesce(v), meta)) }
                    let m2 = Meta { aff: s.srcs[j].cols[m].aff, coll: Some((s.srcs[j].cols[m].coll, false)), json: false };
                    let (aff, coll) = Self::joint(meta, m2);
                    s.used.borrow_mut().extend([x, y]);
                    let c = X::Cmp(Op::Eq, Box::new(left), Box::new(X::Reg(y)), aff, coll);
                    self.joins.push((c, tag, me));
                }
                if *kind == Join::Cross { self.fixed = true }
            }
        }
        Ok(())
    }
    #[allow(clippy::too_many_arguments)]
    fn add_query(&mut self, sel: Sel, from: usize, names: Vec<String>, shown: String, db: Option<String>, s: &mut Scope, levels: &mut Vec<Level>) {
        let meta = sel.meta.clone();
        let sub = Rc::new(self.as_sub(sel, from));
        let base = self.take(names.len() + 1);
        s.srcs.push(Src { alias: None, name: shown, db, base, rowid: false, cols: names.iter().zip(&meta).map(|(n, m)| SCol { name: n.clone(), aff: m.aff, coll: m.coll.map_or(Collation::Binary, |c| c.0), hide: false, hidden: false }).collect() });
        let mut l = self.level(Source::Query(sub.clone()), base, names.len());
        if matches!(sub.sel.body, Body::Compound(..)) { l.reals = (0..names.len()).filter(|i| meta[*i].aff == Some(Aff::Real)).collect() }
        levels.push(l);
    }
    fn level(&mut self, src: Source, base: usize, width: usize) -> Level { Level { id: self.id(), hint: Hint::None, src, base, width, access: Access::Scan(false), left: false, right: false, on: vec![], tests: vec![], need: vec![true; width], made: vec![], defaults: vec![], slots: vec![], reals: vec![], quick: vec![] } }
    /// A table as a source, with what it takes to fill in columns that are not stored.
    pub fn table_level(&mut self, t: &Rc<Table>, base: usize) -> Res<Level> {
        self.looked_at.push((t.db, t.root));
        let mut l = self.level(Source::Table(t.clone()), base, t.cols.len());
        l.made = self.generated(t, base, true)?;
        let none = Scope::default();
        for (i, c) in t.cols.iter().enumerate() { if let Some((d, _)) = &c.default { let (x, _) = self.expr(d, &none)?; l.defaults.push((i, if c.aff == Aff::Blob { x } else { affine(x, c.aff) })) } }
        Ok(l)
    }
    /// Generated columns in an order in which each finds what it needs.
    pub fn generated(&mut self, t: &Rc<Table>, base: usize, only_virtual: bool) -> Res<Vec<(usize, X)>> {
        if !t.generated() { return Ok(vec![]) }
        let s = Scope { srcs: vec![table_src(t, base, t.name.clone(), None)], ..Scope::default() };
        let mut v = vec![];
        for (i, c) in t.cols.iter().enumerate() { if let Some((e, stored)) = &c.gen { let (x, _) = self.expr(e, &s)?; if !(only_virtual && *stored) { v.push((i, affine(x, c.aff))) } } }
        let (mut out, mut left) = (vec![], v);
        while !left.is_empty() {
            let n = left.len();
            let wait: Vec<usize> = left.iter().map(|x| base + x.0).collect();
            let (ok, rest): (Vec<_>, Vec<_>) = left.into_iter().partition(|(_, x)| { let mut free = true; reads(x, &mut |r| free &= !wait.contains(&r)); free });
            out.extend(ok);
            left = rest;
            if left.len() == n { return err(format!("generated column loop on \"{}\"", t.cols[left[0].0].name)) }
        }
        Ok(out)
    }

    #[allow(clippy::type_complexity)]
    fn core(&mut self, c: &Core, up: Option<&Scope>, order: &[Term], limited: bool) -> Res<(Core_, Vec<String>, Vec<Meta>, Vec<Sort>)> {
        let q = match c {
            Core::Values(v) => {
                let s = Scope { up, ..Scope::default() };
                let rows = v.iter().map(|r| r.iter().map(|e| self.x(e, &s)).collect::<Res<Vec<_>>>()).collect::<Res<Vec<_>>>()?;
                let n = rows[0].len();
                let mut sorts = vec![];
                for t in order { match &t.e.k { Ex::Lit(Int(i)) if *i >= 1 && *i as usize <= n => sorts.push(Sort { x: *i as usize - 1, desc: t.desc, first: t.nulls.unwrap_or(!t.desc), coll: Collation::Binary }), Ex::Id(w, _) if (1..=n).any(|i| same(&w[0], &format!("column{i}"))) => { let i = (1..=n).find(|i| same(&w[0], &format!("column{i}"))).expect("found"); sorts.push(Sort { x: i - 1, desc: t.desc, first: t.nulls.unwrap_or(!t.desc), coll: Collation::Binary }) } _ => return err("1st ORDER BY term does not match any column in the result set") } }
                return Ok((Core_ { values: Some(rows), colls: vec![Collation::Binary; n], ..Core_::default() }, (1..=n).map(|i| format!("column{i}")).collect(), vec![PLAIN; n], sorts));
            }
            Core::Query(q) => q,
        };
        let (exists, mine) = (std::mem::replace(&mut self.exists, false), std::mem::replace(&mut self.finds, false));
        let mut s = Scope { up, windows: q.windows.clone(), ..Scope::default() };
        let (mut levels, mut conds) = (vec![], vec![]);
        let (joins, fixed) = (std::mem::take(&mut self.joins), std::mem::replace(&mut self.fixed, false));
        let mut sources = 1;
        let mut f = q.from.as_ref();
        while let Some(From::Join(l, ..)) = f { sources += 1; f = Some(l) }
        if sources > 200 { return err("too many FROM clause terms, max: 200") }
        if sources > 64 { return err("at most 64 tables in a join") }
        if let Some(f) = &q.from { self.from(f, &mut s, &mut levels, &mut conds)? }
        let (using, fixed) = (std::mem::replace(&mut self.joins, joins), std::mem::replace(&mut self.fixed, fixed));
        if levels.len() > 64 { return err("at most 64 tables in a join") }
        // what is selected
        let mut outs: Vec<(Expr, String, Option<(X, Meta)>)> = vec![];
        let blank = Expr { k: Ex::Lit(Null), at: (0, 0) };
        for o in &q.cols {
            let mut star = |of: Option<&String>| -> Res<()> {
                let mut any = false;
                for (k, src) in s.srcs.iter().enumerate() {
                    if of.is_some_and(|n| !same(n, &src.name)) { continue }
                    any = true;
                    // with two sources of one name there is no telling which is meant
                    if let Some(two) = s.srcs.iter().enumerate().find(|(j, x)| *j != k && !x.name.is_empty() && same(&x.name, &src.name) && x.db == src.db) { if let Some(c) = src.cols.iter().find(|c| !c.hidden && !c.hide && two.1.cols.iter().any(|d| !d.hidden && same(&c.name, &d.name))) { return err(format!("ambiguous column name: {}.{}.{}", src.db.as_deref().unwrap_or("*"), src.name, c.name)) } }
                    for (i, c) in src.cols.iter().enumerate() {
                        if c.hidden || (c.hide && of.is_none()) { continue }
                        let m = Meta { aff: c.aff, coll: Some((c.coll, false)), json: false };
                        let x = s.merged.iter().find(|m| of.is_none() && same(&m.0, &c.name)).map_or(X::Reg(src.base + i), |m| m.1.clone());
                        reads(&x, &mut |r| { s.used.borrow_mut().insert(r); });
                        outs.push((blank.clone(), c.name.clone(), Some((x, m))));
                    }
                }
                if !any { return err(of.map_or("no tables specified".into(), |n| format!("no such table: {n}"))) }
                Ok(())
            };
            match o {
                Out::Star => star(None)?,
                Out::Of(n) => star(Some(n))?,
                Out::Expr(e, n) => {
                    let name = n.clone().unwrap_or_else(|| match &e.k { Ex::Id(v, _) => { let last = &v[v.len() - 1]; s.srcs.iter().find_map(|x| x.cols.iter().find(|c| same(&c.name, last)).map(|c| c.name.clone())).unwrap_or_else(|| if ["rowid", "oid", "_rowid_"].iter().any(|w| same(w, last)) { s.srcs.iter().filter(|x| v.len() < 2 || same(&x.name, &v[v.len() - 2])).find_map(|x| x.alias.clone()).unwrap_or(last.clone()) } else { self.sql.get(e.at.0..e.at.1).unwrap_or(last).to_string() }) } _ => self.words(e.at) });
                    outs.push((e.clone(), name, None));
                }
            }
        }
        *s.aliases.borrow_mut() = q.cols.iter().filter_map(|o| if let Out::Expr(e, Some(n)) = o { Some((n.clone(), e.clone())) } else { None }).collect();
        // conditions are tested as soon as their sources are there
        if let Some(f) = &q.filter { let mut v = vec![]; split(f, &mut v); conds.extend(v.into_iter().map(|e| (e, None))) }
        let mut tests: Vec<(X, Option<usize>)> = vec![];
        for (e, t) in &conds { let x = self.x(e, &s)?; let mut v = vec![]; split_x(x, &mut v); tests.extend(v.into_iter().map(|x| (x, *t))) }
        for (x, t, _) in using { tests.push((x, t)) }
        // outputs, grouping, windows
        let grouped = !q.group.is_empty();
        s.agg_ok.set(true);
        s.win_ok.set(true);
        s.used.take();
        let mut out = vec![];
        let mut meta = vec![];
        // names given to outputs do not count among the outputs themselves
        let aliases = std::mem::take(&mut *s.aliases.borrow_mut());
        for (e, _, x) in &outs { let (x, m) = match x { Some((x, m)) => { reads(x, &mut |r| { s.used.borrow_mut().insert(r); }); (x.clone(), *m) } None => match self.expr(e, &s) { Err(e) if exists && e.message.starts_with("misuse of aggregate: ") => { s.agg_ok.set(true); s.win_ok.set(true); (X::Lit(Null), PLAIN) } r => r? } }; if matches!(x, X::Row(_)) || (Self::width(&x) > 1) { return err(format!("sub-select returns {} columns - expected 1", Self::width(&x))) } out.push(x); meta.push(m) }
        *s.aliases.borrow_mut() = aliases;
        if q.having.is_some() && !grouped && s.aggs.borrow().is_empty() { return err("HAVING clause on a non-aggregate query") }
        let having = match &q.having { Some(h) => { s.win_ok.set(false); let x = self.x(h, &s)?; s.win_ok.set(true); Some(x) } None => None };
        let (mut extra, mut sorts) = (vec![], vec![]);
        // sorting does not make a query one about groups
        s.agg_ok.set(grouped || q.from.is_none() || having.is_some() || !s.aggs.borrow().is_empty());
        for (i, t) in order.iter().enumerate() {
            let (mut e, mut coll) = (&t.e, None);
            while let Ex::Collate(x, c) = &e.k { coll = Some(collation(c)?); e = x }
            let at = match &e.k {
                _ if ordinal(e).is_some() => { let n = &ordinal(e).expect("checked"); if *n < 1 || *n as usize > out.len() { return err(format!("{} ORDER BY term out of range - should be between 1 and {}", nth(i + 1), out.len())) } Some(*n as usize - 1) }
                Ex::Id(n, _) if n.len() == 1 => q.cols.iter().any(|o| matches!(o, Out::Expr(_, Some(a)) if same(a, &n[0]))).then(|| outs.iter().position(|o| same(&o.1, &n[0]) && o.2.is_none())).flatten(),
                _ => None,
            };
            let at = match at { Some(i) => { coll = coll.or(meta[i].coll.map(|c| c.0)); i } None => {
                let (x, m) = self.expr(e, &s)?;
                coll = coll.or(m.coll.map(|c| c.0));
                if q.distinct { match out.iter().position(|o| same_x(o, &x)) { Some(i) => i, None => { extra.push(x); out.len() + extra.len() - 1 } } } else { match out.iter().position(|o| same_x(o, &x)) { Some(i) => i, None => { extra.push(x); out.len() + extra.len() - 1 } } }
            } };
            sorts.push(Sort { x: at, desc: t.desc, first: t.nulls.unwrap_or(!t.desc), coll: coll.unwrap_or(Collation::Binary) });
        }
        s.agg_ok.set(false);
        s.win_ok.set(false);
        let aggs = s.aggs.take();
        let wins = s.wins.take();
        let after = s.used.take();
        let mut group = None;
        if grouped || !aggs.is_empty() || (having.is_some()) {
            if !grouped && aggs.is_empty() && having.is_some() { return err("HAVING clause on a non-aggregate query") }
            let (mut keys, mut colls) = (vec![], vec![]);
            for (i, e) in q.group.iter().enumerate() {
                let (mut g, mut coll) = (e, None);
                while let Ex::Collate(x, c) = &g.k { coll = Some(collation(c)?); g = x }
                let (x, m) = match &g.k { _ if ordinal(g).is_some() => { let n = &ordinal(g).expect("checked"); if *n < 1 || *n as usize > outs.len() { return err(format!("{} GROUP BY term out of range - should be between 1 and {}", nth(i + 1), outs.len())) } let o = &outs[*n as usize - 1]; match &o.2 { Some(x) => x.clone(), None => self.expr(&o.0, &s).map_err(|e| if e.message.starts_with("misuse of aggregate") { super::Fault { message: "aggregate functions are not allowed in the GROUP BY clause".into(), ..(*e.of).clone() }.into() } else { e })? } } _ => self.expr(g, &s)? };
                keys.push(x);
                colls.push(coll.or(m.coll.map(|c| c.0)).unwrap_or(Collation::Binary));
            }
            group = Some(Group { first: false, keys, colls, aggs });
        }
        let mut core = Core_ { values: None, levels, pre: vec![], group, having, wins, out, extra, distinct: q.distinct, colls: meta.iter().map(|m| m.coll.map_or(Collation::Binary, |c| c.0)).collect(), keep: after.iter().copied().filter(|r| s.srcs.iter().any(|x| (x.base..=x.base + x.cols.len()).contains(r))).collect(), sorted: false };
        // columns nobody looks at are not read
        let mut need: BTreeSet<usize> = BTreeSet::new();
        core_reads(&core, &mut |r| { need.insert(r); }, &mut true);
        for (x, _) in &tests { reads(x, &mut |r| { need.insert(r); }) }
        for l in &core.levels { for (i, x) in &l.made { if need.contains(&(l.base + i)) || core.levels.len() == 1 { reads(x, &mut |r| { need.insert(r); }) } } }
        for l in &core.levels { for (_, x) in &l.made { reads(x, &mut |r| { need.insert(r); }) } }
        for l in &mut core.levels { for i in 0..l.width { l.need[i] = need.contains(&(l.base + i)) } }
        // the highest or lowest value is the first in an index
        let best = match &core.group { Some(Group { keys, aggs, .. }) if keys.is_empty() && core.wins.is_empty() && core.levels.len() == 1 => match &aggs[..] { [AggPlan { kind: k @ (Agg::Min | Agg::Max), args, filter: None, order, coll, .. }] if order.is_empty() && matches!(args[0], X::Reg(_)) => Some((args[0].clone(), Sort { x: 0, desc: *k == Agg::Max, first: *k == Agg::Min, coll: *coll })), _ => None }, _ => None };
        if let Some((x, s)) = best {
            let out = std::mem::replace(&mut core.out, vec![x]);
            let group = core.group.take();
            let r = self.arrange(&mut core, tests, &[s], true, fixed, mine);
            (core.out, core.group) = (out, group);
            r?;
            if let Some(g) = &mut core.group { g.first = core.sorted }
            core.sorted = false;
        } else { self.arrange(&mut core, tests, &sorts, limited, fixed, mine)? }
        let names = outs.into_iter().map(|o| o.1).collect();
        Ok((core, names, meta, sorts))
    }

    // ---- the order of a join, and how to read each source ----

    fn size(&mut self, l: &Level) -> f64 { match &l.src { Source::Table(t) => self.c.estimate(t), Source::Func(..) => 20.0, _ => 1000.0 } }
    /// How the sources of a query are read, and in which order.
    fn arrange(&mut self, core: &mut Core_, tests: Vec<(X, Option<usize>)>, sorts: &[Sort], limited: bool, fixed: bool, mine: bool) -> Res<()> {
        let n = core.levels.len();
        let range = |l: &Level| l.base..l.base + l.width + 1;
        let ranges: Vec<_> = core.levels.iter().map(range).collect();
        // which sources a condition needs
        let mask = |x: &X| { let mut m = 0u128; reads(x, &mut |r| if let Some(i) = ranges.iter().position(|a| a.contains(&r)) { m |= 1 << i }); m };
        if n > 100 { return err("at most 64 tables in a join") }
        let mut tests: Vec<(X, Option<usize>, u128)> = tests.into_iter().map(|(x, t)| { let m = mask(&x); (x, t, m) }).collect();
        // rows that a RIGHT JOIN finds no partner for went through no other join, and for the others
        // WHERE may not drop a partner before it was counted
        let last = core.levels.iter().rposition(|l| l.right);
        for (_, tag, m) in &mut tests {
            *tag = match (*tag, last) { (Some(t), None) if t >= INNER => None, (Some(t), Some(_)) if t >= INNER => Some(t - INNER), (None, Some(r)) if *m != 0 && *m >> (r + 1) == 0 => Some(r + WAIT), (t, _) => t };
        }
        // an outer join whose blank rows WHERE would drop anyway is an inner one
        if last.is_none() {
            loop {
                let Some(i) = (0..n).find(|i| core.levels[*i].left && tests.iter().any(|(x, tag, _)| tag.is_none() && drops(x, &ranges[*i]))) else { break };
                core.levels[i].left = false;
                for t in &mut tests { if t.1 == Some(i) { t.1 = None } }
            }
        }
        // what needs a query is tested last
        let dear = |x: &X| { let mut y = false; walk(x, &mut |x| y |= matches!(x, X::Sub(..) | X::Exists(_) | X::InSel(..))); y };
        tests.sort_by_cached_key(|t| dear(&t.0));
        // equal columns are equal to the same constants
        let mut more = vec![];
        for (x, t, _) in &tests { if let (X::Cmp(Op::Eq, a, b, aff, c), None) = (x, t) { if let (X::Reg(p), X::Reg(q)) = (&**a, &**b) { for (y, u, m) in &tests { if let (X::Cmp(Op::Eq, d, e, aff2, c2), None) = (y, u) { if m.count_ones() == 1 && matches!(**e, X::Lit(_) | X::Bind(_)) && aff == aff2 && c == c2 { if let X::Reg(r) = **d { let o = if r == *p { *q } else if r == *q { *p } else { continue }; more.push(X::Cmp(Op::Eq, Box::new(X::Reg(o)), e.clone(), *aff, *c)) } } } } } } }
        for x in more { let m = mask(&x); tests.push((x, None, m)) }
        let outer = core.levels.iter().any(|l| l.left || l.right);
        let sizes: Vec<f64> = (0..n).map(|i| { let l = std::mem::replace(&mut core.levels[i], self.level(Source::Cte(0), 0, 0)); let s = self.size(&l); core.levels[i] = l; s }).collect();
        let (mut done, mut place) = (0u128, vec![]);
        // a function takes the arguments it was not given from conditions on its hidden columns
        for (me, l) in core.levels.iter_mut().enumerate() {
            let Source::Func(n, a) = &mut l.src else { continue };
            let cols = super::pragma::columns(n);
            let first = cols.iter().take_while(|c| !c.1).count();
            let range = l.base..l.base + l.width + 1;
            for k in first + a.len()..cols.len() {
                let free = |x: &X| { let mut y = simple(x); reads(x, &mut |r| y &= !range.contains(&r)); y };
                let Some(x) = tests.iter().filter(|(_, t, _)| t.is_none() && !l.left || *t == Some(me)).find_map(|(x, ..)| match x { X::Cmp(Op::Eq, a, b, ..) => match (&**a, &**b) { (X::Reg(r), y) | (y, X::Reg(r)) if *r == l.base + k && free(y) => Some(y.clone()), _ => None }, _ => None }) else { break };
                a.push(x);
            }
        }
        // function arguments need the sources they mention
        let args: Vec<u128> = core.levels.iter().map(|l| if let Source::Func(_, a) = &l.src { a.iter().fold(0, |m, x| m | mask(x)) } else { 0 }).collect();
        for _ in 0..n {
            let mut best: Option<(f64, usize)> = None;
            for i in (0..n).filter(|i| done >> i & 1 == 0) {
                if args[i] & !done != 0 { continue }
                // sources stay in order around outer joins
                if (outer || fixed) && i != place.len() { continue }
                let (_, cost) = self.access(&core.levels[i], i, &tests, done, sizes[i], &[], false, mine);
                // one that is joined to what is there goes before one that is not
                let joined = place.is_empty() || tests.iter().any(|t| t.2 >> i & 1 == 1 && t.2 & done != 0 && t.2 & !(done | 1 << i) == 0);
                let cost = if joined { cost } else { cost * 1000.0 };
                if best.is_none_or(|b| cost < b.0) { best = Some((cost, i)) }
            }
            let Some((_, i)) = best else { return err("a table-valued function needs a later table") };
            place.push(i);
            done |= 1 << i;
        }
        // the order asked for, if the first source can give it
        let plain = core.group.is_none() && core.wins.is_empty() && !core.distinct && !sorts.is_empty();
        let mut want: Vec<(usize, bool)> = vec![];
        if plain && n >= 1 { for o in sorts { let x = core.out.get(o.x).unwrap_or_else(|| &core.extra[o.x - core.out.len()]); match x { X::Reg(r) if ranges[place[0]].contains(r) && o.first != o.desc => want.push((r - ranges[place[0]].start, o.desc)), _ => { want.clear(); break } } } }
        let want_coll: Vec<Collation> = sorts.iter().map(|o| o.coll).collect();
        let mut old: Vec<Option<Level>> = std::mem::take(&mut core.levels).into_iter().map(Some).collect();
        let mut done = 0u128;
        let mut sorted = false;
        core.pre = tests.iter().filter(|t| t.2 == 0 && t.1.is_none()).map(|t| t.0.clone()).collect();
        for (k, i) in place.iter().enumerate() {
            let mut l = old[*i].take().expect("once");
            let ask: Vec<(usize, bool, Collation)> = if k == 0 && want.len() == sorts.len() && last.is_none() { want.iter().zip(&want_coll).map(|(w, c)| (w.0, w.1, *c)).collect() } else { vec![] };
            self.stuck = false;
            let (a, _) = self.access(&l, *i, &tests, done, sizes[*i], &ask, limited, mine);
            if std::mem::take(&mut self.stuck) { return err("no query solution") }
            l.access = a.0;
            l.fill_slots();
            if k == 0 { sorted = a.1 }
            done |= 1 << i;
            let mut rest = vec![];
            for (x, t, m) in std::mem::take(&mut tests) {
                match t {
                    Some(j) if j == *i + WAIT => l.tests.push(x),
                    Some(j) if j == *i => if m & !done == 0 { l.on.push(x) } else { return err("ON clause references tables to its right") },
                    None if m & !done == 0 && m != 0 => l.tests.push(x),
                    _ => rest.push((x, t, m)),
                }
            }
            tests = rest;
            if !l.right && !matches!(l.access, Access::Hash(_)) {
                let range = l.base..l.base + l.width + 1;
                let places = l.slots.clone();
                let quick = |x: X| -> Result<Quick, X> {
                    let free = |x: &X| { let mut y = !shaky(x) && !matches!(x, X::Sub(..) | X::Row(_)); reads(x, &mut |r| y &= !range.contains(&r)); walk(x, &mut |x| y &= !matches!(x, X::Sub(..) | X::Exists(_) | X::InSel(..))); y };
                    let place = |x: &X| if let X::Reg(r) = x { if *r >= range.start && *r + 1 < range.end { places.iter().position(|s| *s == (r - range.start, false)) } else { None } } else { None };
                    let (at, op, with, aff) = match &x {
                        X::Cmp(op @ (Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge), a, b, aff, Collation::Binary) => match (place(a), place(b)) { (Some(i), _) if free(b) => (i, Some(*op), (**b).clone(), *aff), (_, Some(i)) if free(a) => (i, Some(match op { Op::Lt => Op::Gt, Op::Le => Op::Ge, Op::Gt => Op::Lt, Op::Ge => Op::Le, o => *o }), (**a).clone(), *aff), _ => return Err(x) },
                        X::Fn("like", v, ..) if v.len() == 2 && free(&v[0]) => match place(&v[1]) { Some(i) => (i, None, v[0].clone(), None), _ => return Err(x) },
                        _ => return Err(x),
                    };
                    Ok(Quick { at, op, with, aff, all: x })
                };
                for v in if l.left { vec![&mut l.on] } else { vec![&mut l.on, &mut l.tests] } { for x in std::mem::take(v) { match quick(x) { Ok(q) => l.quick.push(q), Err(x) => v.push(x) } } }
            }
            core.levels.push(l);
        }
        core.sorted = sorted;
        // with no source at all, every condition is for the one row there is
        if n == 0 { core.pre.extend(tests.into_iter().map(|t| t.0)) }
        Ok(())
    }
    /// The best way to read a source when those in `done` are known, whether it comes in the order
    /// asked for, and about how many rows it takes to look at.
    #[allow(clippy::too_many_arguments)]
    fn access(&mut self, l: &Level, me: usize, tests: &[(X, Option<usize>, u128)], done: u128, size: f64, ask: &[(usize, bool, Collation)], limited: bool, mine: bool) -> ((Access, bool), f64) {
        if l.right { return ((Access::Scan(false), false), size) }
        let range = l.base..l.base + l.width + 1;
        // conditions on a column that the sources so far decide
        struct Hit<'x> { col: usize, op: Op, x: &'x X, aff: Option<Aff>, coll: Collation }
        enum More<'x> { List(usize, &'x [X], Option<Aff>, Collation), Query(usize, &'x Rc<Sub>, Option<Aff>, Collation) }
        let (mut hits, mut many) = (vec![], vec![]);
        for (x, tag, m) in tests {
            if m >> me & 1 == 0 || m & !(done | 1 << me) != 0 { continue }
            // WHERE does not choose what matches in an outer join
            if l.left && *tag != Some(me) { continue }
            if tag.is_some() && *tag != Some(me) { continue }
            let free = |x: &X| { let mut y = true; reads(x, &mut |r| y &= !range.contains(&r)); y };
            match x {
                X::Cmp(op @ (Op::Eq | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is), a, b, aff, coll) => {
                    if let (X::Reg(r), true) = (&**a, free(b)) { if range.contains(r) { hits.push(Hit { col: r - l.base, op: *op, x: b, aff: *aff, coll: *coll }); continue } }
                    if let (X::Reg(r), true) = (&**b, free(a)) { if range.contains(r) { hits.push(Hit { col: r - l.base, op: match op { Op::Lt => Op::Gt, Op::Le => Op::Ge, Op::Gt => Op::Lt, Op::Ge => Op::Le, o => *o }, x: a, aff: *aff, coll: *coll }) } }
                }
                X::Null(false, a) => if let X::Reg(r) = &**a { if range.contains(r) { hits.push(Hit { col: r - l.base, op: Op::Is, x: &X::Lit(Null), aff: None, coll: Collation::Binary }) } },
                X::In(false, a, v, aff, coll) => if let X::Reg(r) = &**a { if range.contains(r) && v.iter().all(free) { many.push(More::List(r - l.base, v, *aff, *coll)) } },
                X::InSel(false, a, q, how) => if let [X::Reg(r)] = &a[..] { if range.contains(r) && q.outer.iter().all(|r| !range.contains(r)) { many.push(More::Query(r - l.base, q, how[0].0, how[0].1)) } },
                _ => {}
            }
        }
        let scan = size.max(1.0);
        let t = match &l.src {
            Source::Table(t) => t.clone(),
            _ => {
                let eq: Vec<_> = hits.iter().filter(|h| h.op == Op::Eq && h.col < l.width).map(|h| (h.col, h.x.clone(), h.aff, h.coll)).collect();
                if done != 0 && !eq.is_empty() && !matches!(l.src, Source::Func(..)) { return ((Access::Hash(eq), false), 12.0) }
                return ((Access::Scan(false), false), scan);
            }
        };
        let is_row = |c: usize| t.clustered.is_none() && (c == l.width || Some(c) == t.alias);
        let fits = |c: usize, a: Option<Aff>| match a { None => true, Some(Aff::Text) => t.cols.get(c).is_some_and(|c| c.aff == Aff::Text), _ => t.cols.get(c).is_none_or(|c| c.aff.is_num()) };
        let ordered = |cols: &[(usize, bool)], skip: usize, colls: &[Collation], unique_end: bool| -> Option<bool> {
            // do these columns, after `skip` constant ones, give the order asked for; and is it backwards?
            if ask.is_empty() { return None }
            let mut rev = None;
            let mut k = skip;
            for (c, desc, coll) in ask {
                if hits.iter().any(|h| h.col == *c && h.op == Op::Eq) { continue }
                if k >= cols.len() { return if unique_end { rev.or(Some(false)) } else { None } }
                if cols[k].0 != *c && !(is_row(*c) && cols[k].0 == l.width) { return None }
                if cols[k].0 != l.width && colls[k] != *coll { return None }
                let r = cols[k].1 != *desc;
                if rev.is_some_and(|x| x != r) { return None }
                rev = Some(r);
                k += 1;
            }
            rev.or(Some(false))
        };
        let mut best: ((Access, bool), f64) = ((Access::Scan(false), false), scan * 1.1);
        if t.clustered.is_none() {
            if let Some(h) = hits.iter().find(|h| is_row(h.col) && h.op == Op::Eq) { return ((Access::Rowid(h.x.clone()), !ask.is_empty()), 1.0) }
            for m in &many { match m { More::List(c, v, ..) if is_row(*c) && v.len() <= 1000 => best = ((Access::RowidIn(v.to_vec(), None), false), v.len() as f64 * 1.5), More::Query(c, q, ..) if is_row(*c) => if 30.0 < best.1 { best = ((Access::RowidIn(vec![], Some((*q).clone())), false), 30.0) }, _ => {} } }
            let side = |up: bool| hits.iter().find(|h| is_row(h.col) && if up { matches!(h.op, Op::Gt | Op::Ge) } else { matches!(h.op, Op::Lt | Op::Le) }).map(|h| (h.x.clone(), matches!(h.op, Op::Ge | Op::Le)));
            let (lo, hi) = (side(true), side(false));
            let back = ordered(&[(l.width, false)], 0, &[Collation::Binary], true);
            let cost = scan * if lo.is_some() && hi.is_some() { 0.1 } else if lo.is_some() || hi.is_some() { 0.3 } else { 1.0 } * if back.is_some() { if limited { 0.05 } else { 0.5 } } else { 1.1 };
            if cost < best.1 && (lo.is_some() || hi.is_some() || back.is_some()) { best = ((Access::RowidRange(lo, hi, back == Some(true)), back.is_some()), cost) }
        }
        let clustered = t.clustered.iter().map(|i| (i, true));
        for (ix, cluster) in clustered.chain(t.indexes.iter().map(|i| (i, false))) {
            if ix.root == 0 && !cluster { continue }
            match &l.hint { Hint::None => {} Hint::By(n) => if !same(n, &ix.name) { continue }, Hint::Not => if !cluster { continue } }
            // a partial index helps if its condition is one of the query's
            if let Some(f) = &ix.filter {
                let s = Scope { srcs: vec![table_src(&t, l.base, t.name.clone(), None)], ..Scope::default() };
                let Ok(f) = self.x(f, &s) else { continue };
                let mut parts = vec![];
                split_x(f, &mut parts);
                let known = |p: &X| tests.iter().any(|(x, tag, _)| (tag.is_none() && !l.left || *tag == Some(me)) && (same_x(x, p) || matches!((p, x), (X::Null(true, a), X::Cmp(Op::Eq | Op::Lt | Op::Le | Op::Gt | Op::Ge, b, c, ..)) if same_x(a, b) || same_x(a, c))));
                if !parts.iter().all(known) { continue }
            }
            // keys on expressions match when the query has the same expression
            let exprs: Vec<Option<X>> = ix.cols.iter().map(|(k, _)| if let Key::Expr(e) = k { let s = Scope { srcs: vec![table_src(&t, l.base, t.name.clone(), None)], ..Scope::default() }; self.x(e, &s).ok() } else { None }).collect();
            let hit_expr = |i: usize, ops: &[Op]| -> Option<(X, Op, Option<Aff>)> { let e = exprs[i].as_ref()?; tests.iter().filter(|(_, tag, m)| m & !(done | 1 << me) == 0 && (tag.is_none() && !l.left || *tag == Some(me))).find_map(|(x, ..)| if let X::Cmp(op, a, b, aff, c) = x { let free = |x: &X| { let mut y = true; reads(x, &mut |r| y &= !range.contains(&r)); y }; if ops.contains(op) && same_x(a, e) && free(b) && *c == ix.cols[i].1.collation && aff.is_none() { Some(((**b).clone(), *op, *aff)) } else { None } } else { None }) };
            let (mut eq, mut lo, mut hi, mut rows, mut several) = (vec![], None, None, scan, 1.0);
            let mut unique = false;
            for (i, (k, p)) in ix.cols.iter().enumerate() {
                let c = match k { Key::Col(c) => *c, Key::Rowid => l.width, Key::Expr(_) => {
                    if let Some((x, _, a)) = hit_expr(i, &[Op::Eq]) { eq.push(Probe::One(x, a, false)); rows = (rows / 10.0).max(1.0); if i + 1 >= ix.own && ix.unique.is_some() { unique = true } continue }
                    if let Some((x, op, a)) = hit_expr(i, &[Op::Gt, Op::Ge]) { lo = Some((x, op == Op::Ge, a)) }
                    if let Some((x, op, a)) = hit_expr(i, &[Op::Lt, Op::Le]) { hi = Some((x, op == Op::Le, a)) }
                    break;
                } };
                let good = |h: &&Hit| h.col == c && fits(c, h.aff) && (h.coll == p.collation || matches!(h.x, X::Lit(Null)) || t.cols.get(c).is_some_and(|c| c.aff.is_num()) && false);
                if let Some(h) = hits.iter().filter(good).find(|h| matches!(h.op, Op::Eq | Op::Is)) {
                    eq.push(Probe::One(h.x.clone(), h.aff, h.op == Op::Is));
                    rows = (rows / if i == 0 { 30.0 } else { 5.0 }).clamp(1.0, 50.0 * (i == 0) as i32 as f64 + 10.0);
                    if i + 1 >= ix.own && ix.unique.is_some() { unique = true; rows = 1.0 }
                    continue;
                }
                if several == 1.0 {
                    let m = many.iter().find_map(|m| match m { More::List(d, v, a, cl) if *d == c && fits(c, *a) && *cl == p.collation && v.len() <= 1000 => Some((Probe::Many(v.to_vec(), None, *a), v.len() as f64)), More::Query(d, q, a, cl) if *d == c && fits(c, *a) && *cl == p.collation => Some((Probe::Many(vec![], Some((*q).clone()), *a), 25.0)), _ => None });
                    if let Some((m, k)) = m { eq.push(m); several = k.max(1.0); rows = (rows / 30.0).clamp(1.0, 50.0); if i + 1 >= ix.own && ix.unique.is_some() { rows = 1.0 } continue }
                }
                for h in hits.iter().filter(good) { match h.op { Op::Gt | Op::Ge if lo.is_none() => lo = Some((h.x.clone(), h.op == Op::Ge, h.aff)), Op::Lt | Op::Le if hi.is_none() => hi = Some((h.x.clone(), h.op == Op::Le, h.aff)), _ => {} } }
                break;
            }
            if lo.is_some() { rows *= 0.3 }
            if hi.is_some() { rows *= 0.3 }
            let cols: Vec<(usize, bool)> = ix.cols.iter().map(|(k, p)| (match k { Key::Col(c) => *c, Key::Rowid => l.width, Key::Expr(_) => usize::MAX }, p.desc)).collect();
            let colls: Vec<Collation> = ix.cols.iter().map(|c| c.1.collation).collect();
            let back = if several > 1.0 { None } else { ordered(&cols, eq.len(), &colls, unique || cluster) };
            if eq.is_empty() && lo.is_none() && hi.is_none() && back.is_none() && !cluster { continue }
            let covers = cluster || (0..l.width).all(|i| !l.need[i] || cols.iter().any(|c| c.0 == i) || Some(i) == t.alias);
            let covers = covers && !(l.made.iter().any(|m| l.need[m.0]));
            // going from an index to the table costs a search per row
            let mut cost = rows * several * if covers { 1.0 } else { 3.0 };
            if back.is_some() { cost *= if limited { 0.05 } else { 0.5 } }
            if cost < best.1 || (cluster && cost <= best.1) { best = ((Access::Index { ix: ix.clone(), eq, lo, hi, rev: back == Some(true), covers }, back.is_some()), cost) }
        }
        if done != 0 && matches!(best.0 .0, Access::Scan(_)) || (done != 0 && best.1 > scan * 0.25) {
            let eq: Vec<_> = hits.iter().filter(|h| h.op == Op::Eq).map(|h| (h.col, h.x.clone(), h.aff, h.coll)).collect();
            if !eq.is_empty() { return ((Access::Hash(eq), false), 10.0 + scan / 50.0) }
        }
        // all rows, then: from the smallest index that has all it takes, as SQLite does, whose order programs get used to
        let whole = l.hint == Hint::None && match &best.0 .0 { Access::Scan(_) => true, Access::Index { eq, lo: None, hi: None, .. } => eq.is_empty() && !best.0 .1 && t.clustered.is_some(), _ => false };
        if whole && !mine {
            let all = t.row_room().max(1);
            let mut least = if t.clustered.is_none() { 15 } else { i32::MAX };
            for ix in t.indexes.iter().rev().filter(|i| i.root > 0 && i.filter.is_none()).chain(&t.clustered) {
                let has = |c: usize| ix.cols.iter().any(|(k, _)| matches!(k, Key::Col(d) if *d == c));
                if !(0..l.width).all(|i| !l.need[i] || has(i) || Some(i) == t.alias) || l.made.iter().any(|m| l.need[m.0]) { continue }
                let size = t.key_room(ix);
                if t.clustered.is_none() && size >= all { continue }
                let cost = 15 * size / all;
                if cost < least { least = cost; best = ((Access::Index { ix: ix.clone(), eq: vec![], lo: None, hi: None, rev: false, covers: true }, false), scan) }
            }
        }
        if let Hint::By(n) = &l.hint {
            if let (true, Some(ix)) = (!matches!(&best.0 .0, Access::Index { ix, .. } if same(&ix.name, n)), t.indexes.iter().find(|i| same(&i.name, n))) {
                let covers = (0..l.width).all(|i| !l.need[i] || Some(i) == t.alias || ix.cols.iter().any(|(k, _)| matches!(k, Key::Col(d) if *d == i))) && !l.made.iter().any(|m| l.need[m.0]);
                if ix.filter.is_some() { self.stuck = true }
                best = ((Access::Index { ix: ix.clone(), eq: vec![], lo: None, hi: None, rev: false, covers }, false), scan * 3.0);
            }
        }
        best
    }
}
static FNS: std::sync::Mutex<std::collections::BTreeMap<String, &'static str>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
/// What json_extract gives other JSON is not always text that is JSON.
fn as_json(x: &mut X) { if let X::Fn(n @ "json_extract", ..) = x { *n = "\0json_extract" } }
fn func_json(n: &str) -> bool { super::json::makes(n) }
pub fn affine(x: X, a: Aff) -> X { X::Fn(match a { Aff::Blob => return x, Aff::Text => "\0text", Aff::Numeric => "\0numeric", Aff::Integer => "\0integer", Aff::Real => "\0real" }, vec![x], vec![], Collation::Binary) }
pub fn table_src(t: &Table, base: usize, name: String, db: Option<String>) -> Src { Src { alias: t.alias.map(|a| t.cols[a].name.clone()), name, db, base, rowid: t.clustered.is_none() && t.view.is_none(), cols: t.cols.iter().map(|c| SCol { name: c.name.clone(), aff: Some(c.aff), coll: c.coll, hide: false, hidden: false }).collect() } }
/// The text of an expression without places in the source, to compare two.
fn strip(e: &Expr) -> String {
    let s = format!("{e:?}");
    let mut out = String::with_capacity(s.len());
    let mut rest = &s[..];
    while let Some(i) = rest.find("at: (") { out += &rest[..i]; rest = rest[i..].split_once(')').map_or("", |r| r.1) }
    (out + rest).to_ascii_lowercase()
}
/// Does it run no query?
pub fn simple(x: &X) -> bool { let mut y = true; walk(x, &mut |x| y &= !matches!(x, X::Sub(..) | X::Exists(_) | X::InSel(..))); y }
fn split_x(x: X, out: &mut Vec<X>) { if let X::And(a, b) = x { split_x(*a, out); split_x(*b, out) } else { out.push(x) } }
pub fn same_x(a: &X, b: &X) -> bool { let simple = |x: &X| { let mut y = true; walk(x, &mut |x| y &= !matches!(x, X::Sub(..) | X::Exists(_) | X::InSel(..))); y && !shaky(x) }; simple(a) && simple(b) && format!("{a:?}") == format!("{b:?}") }
fn nth(n: usize) -> String { format!("{n}{}", match (n % 10, n % 100) { (1, k) if k != 11 => "st", (2, k) if k != 12 => "nd", (3, k) if k != 13 => "rd", _ => "th" }) }
/// Could a query read a table of this name?
fn mentions(q: &Select, n: &str) -> bool { format!("{q:?}").to_ascii_lowercase().contains(&format!("name: {:?}", n.to_ascii_lowercase())) }
/// A query that passes on all rows of another.
fn whole(sub: Rc<Sub>, n: usize, p: &mut Planner) -> Core_ {
    let base = p.take(n + 1);
    let colls = sub.sel.meta.iter().map(|m| m.coll.map_or(Collation::Binary, |c| c.0)).collect();
    let reals = if matches!(sub.sel.body, Body::Compound(..)) { (0..n).filter(|i| sub.sel.meta[*i].aff == Some(Aff::Real)).collect() } else { vec![] };
    let mut l = p.level(Source::Query(sub), base, n);
    l.reals = reals;
    Core_ { levels: vec![l], out: (0..n).map(|i| X::Reg(base + i)).collect(), colls, ..Core_::default() }
}
fn core_reads(c: &Core_, f: &mut dyn FnMut(usize), steady: &mut bool) {
    fn x(a: &X, f: &mut dyn FnMut(usize), steady: &mut bool) { reads(a, f); *steady &= !shaky(a) }
    {
        for r in c.values.iter().flatten().flatten().chain(&c.pre).chain(&c.out).chain(&c.extra).chain(&c.having) { x(r, f, steady) }
        for l in &c.levels {
            for r in l.on.iter().chain(&l.tests).chain(l.quick.iter().map(|q| &q.all)) { x(r, f, steady) }
            match &l.src { Source::Query(q) => { q.outer.iter().for_each(|r| f(*r)); *steady &= q.steady } Source::Func(_, a) => a.iter().for_each(|a| x(a, f, steady)), _ => {} }
            match &l.access { Access::Rowid(a) => x(a, f, steady), Access::RowidIn(v, _) => v.iter().for_each(|a| x(a, f, steady)), Access::RowidRange(a, b, _) => for a in a.iter().chain(b) { x(&a.0, f, steady) }, Access::Index { eq, lo, hi, .. } => { for p in eq { match p { Probe::One(a, ..) => x(a, f, steady), Probe::Many(v, ..) => v.iter().for_each(|a| x(a, f, steady)) } } for a in lo.iter().chain(hi) { x(&a.0, f, steady) } } Access::Hash(v) => for a in v { x(&a.1, f, steady) }, Access::Scan(_) => {} }
        }
        if let Some(g) = &c.group { for k in &g.keys { x(k, f, steady) } for a in &g.aggs { for r in a.args.iter().chain(&a.filter).chain(a.order.iter().map(|o| &o.0)) { x(r, f, steady) } } }
        for w in &c.wins { for r in w.args.iter().chain(&w.filter).chain(w.partition.iter().map(|p| &p.0)).chain(w.order.iter().map(|o| &o.0)) { x(r, f, steady) } for e in [&w.from, &w.to] { if let End::Before(a) | End::After(a) = e { x(a, f, steady) } } }
    }
}
fn sel_reads(s: &Sel, f: &mut dyn FnMut(usize), steady: &mut bool) {
    fn x(a: &X, f: &mut dyn FnMut(usize), steady: &mut bool) { reads(a, f); *steady &= !shaky(a) }
    let core = core_reads;
    match &s.body { Body::Values(v) => v.iter().flatten().for_each(|a| x(a, f, steady)), Body::Core(c) => core(c, f, steady), Body::Compound(c, v) => { core(c, f, steady); v.iter().for_each(|c| core(&c.1, f, steady)) } }
    for a in s.limit.iter().chain(&s.offset) { x(a, f, steady) }
}
