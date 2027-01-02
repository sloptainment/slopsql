//! Statements bound once and run many times.
//!
//! A statement that is run again with other numbers or strings keeps its plan. Each literal (or
//! `?`) becomes a slot with a recipe: the conversions binding asked for, done once per run. A
//! literal that binding used in any other way, such as the 1 in `ORDER BY 1`, must stay the same
//! for the plan to be reused. Plans are for one version of the schema.
use super::ast::*;
use super::bind::*;
use super::value::*;
use crate::cache::{Lit, Shape};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// What to do to a literal before the plan uses it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Step { Cast(Type, Type, Cast), Neg(Type) }
#[derive(Clone, Debug, PartialEq)]
pub struct Slot { pub src: usize, pub steps: Vec<Step> }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind { Int, BigInt, Num, Str }

/// The slots of a statement while it is being bound.
#[derive(Default)]
pub struct Slots {
    /// literals of the text: position, kind and value
    lits: Vec<(usize, Kind, Value)>,
    made: RefCell<Vec<Slot>>,
}
impl std::fmt::Debug for Slots { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("..") } }
impl PartialEq for Slots { fn eq(&self, _: &Slots) -> bool { true } }
impl Slots {
    pub fn of(sql: &str, lits: &[Lit]) -> Slots { Slots { lits: lits.iter().map(|l| { let (k, v) = read(sql, l); (l.start, k, v) }).collect(), ..Slots::default() } }
    /// The literal at this place in the text, if this is really it.
    pub fn literal(&self, pos: usize, v: &Value, t: Type) -> Option<usize> {
        let i = self.lits.binary_search_by_key(&pos, |l| l.0).ok()?;
        let (_, k, w) = &self.lits[i];
        let same = match k { Kind::Int => t == Type::Int, Kind::BigInt => t == Type::BigInt, Kind::Num => t == Type::Numeric(None), Kind::Str => t == Type::Unknown };
        (same && !v.is_null() && v.is_text() == w.is_text() && v.cmp(w).is_eq()).then_some(i)
    }
    pub fn slot(&self, s: Slot) -> usize {
        let mut m = self.made.borrow_mut();
        m.iter().position(|x| *x == s).unwrap_or_else(|| { m.push(s); m.len() - 1 })
    }
    /// The same source with one more step.
    pub fn then(&self, i: usize, step: Step) -> usize { let mut s = self.made.borrow()[i].clone(); s.steps.push(step); self.slot(s) }
    pub fn take(&self) -> Vec<Slot> { self.made.take() }
    fn kinds(&self) -> Vec<Kind> { self.lits.iter().map(|l| l.1).collect() }
}

/// Reads a literal of the text.
fn read(sql: &str, l: &Lit) -> (Kind, Value) {
    let t = &sql[l.start..l.end];
    if l.string {
        let t = &t[1..t.len() - 1];
        return (Kind::Str, if t.contains('\'') { Value::str(t.replace("''", "'")) } else { Value::str(t) });
    }
    if t.len() < 19 && !t.contains('.') {
        let i = t.bytes().fold(0i64, |n, c| n * 10 + (c - b'0') as i64);
        return (if i <= i32::MAX as i64 { Kind::Int } else { Kind::BigInt }, Value::Int(i));
    }
    match (t.parse::<i64>(), Dec::parse(t)) { (Ok(i), _) => (Kind::BigInt, Value::Int(i)), (_, Some(d)) => (Kind::Num, Value::num(d)), _ => (Kind::Num, Value::Null) }
}

fn cook(mut v: Value, steps: &[Step]) -> Res<Value> {
    for s in steps { v = match s { Step::Cast(a, b, how) => cast(v, *a, *b, *how)?, Step::Neg(t) => check_int(v.int().checked_neg(), *t)? } }
    Ok(v)
}

/// Converts a value given for a `?` to what the plan expects there.
pub fn given(n: usize, v: &Value, steps: &[Step]) -> Res<Value> {
    if v.is_null() { return Ok(Value::Null) }
    // the usual case: a whole number for a whole-number column
    if let (Value::Int(i), [] | [Step::Cast(_, Type::SmallInt | Type::Int | Type::BigInt, _)]) = (v, steps) { return match steps { [Step::Cast(_, to, _)] => check_int(Some(*i), *to), _ => Ok(v.clone()) } }
    if v.is_text() { return cook(v.clone(), steps) }
    let from = match v { Value::Bool(_) => Type::Bool, Value::Int(_) => Type::BigInt, Value::Dbl(_) => Type::Double, Value::Date(_) => Type::Date, Value::Time(_) => Type::Time, Value::Ts(_) => Type::Timestamp, Value::Iv(_) => Type::Interval, _ => Type::Numeric(None) };
    let Some((Step::Cast(_, to, how), rest)) = steps.split_first() else { return Ok(v.clone()) };
    // numbers may widen, and whole numbers fit wherever they are in range; nothing is rounded
    let fits = from == *to || can_cast(from, *to, Cast::Implicit) || (from.is_whole() && to.is_whole()) || (to.is_text() && can_cast(from, *to, *how)) || matches!((from, to), (Type::Numeric(_), Type::Numeric(_)));
    if !fits { return err("42804", format!("parameter {n} must be {to}, not {from}")) }
    cook(cast(v.clone(), from, *to, *how)?, rest)
}

pub enum Work { Query(Plan, Heads), Insert(InsertPlan), Change(ChangePlan) }
pub enum Supply { Defaults, Rows(Vec<Vec<Option<B>>>), /** and whether its rows are already rows of the table */ Query(Plan, bool) }
pub type Heads = Rc<[(String, Type)]>;
pub struct InsertPlan { pub table: Rc<str>, /** every column gets a value, in order */ pub full: bool, pub ix: Vec<usize>, pub supply: Supply, pub target: Option<Vec<usize>>, pub update: Option<(Vec<(usize, B)>, Option<B>)>, pub ret: Option<(Heads, Plan)> }
pub struct ChangePlan { pub table: Rc<str>, pub ctes: Vec<CtePlan>, pub from: FromPlan, pub filter: Option<B>, /** by column */ pub set: Option<Vec<(usize, B)>>, /** the columns written, generated ones included */ pub cols: Rc<[usize]>, /** there are CHECKs or generated columns */ pub checks: bool, pub ret: Option<(Heads, Plan)> }

pub struct Program { /** does it take a large stack? */ pub deep: bool, pub work: Work, pub slots: Vec<Slot> }

/// A plan for a shape, and when it applies.
struct Known { version: u64, kinds: Vec<Kind>, /** literals that must read exactly like this */ fixed: Vec<(usize, Box<str>)>, /** `None`: this shape has no reusable plan */ program: Option<Rc<Program>> }

#[derive(Default)]
pub struct Plans { known: HashMap<Vec<u8>, Vec<Known>, std::hash::BuildHasherDefault<super::exec::Fast>>, pub shape: Shape, pub values: Vec<Value> }
impl Plans {
    /// The plan for the statement at `p`, leaving its parameters in `values` and its shape in
    /// `shape`. `Some(None)` if it is known to have none.
    pub fn find(&mut self, sql: &str, p: usize, version: u64) -> Option<Option<Rc<Program>>> {
        if !self.shape.read(sql, p) { return None }
        let sh = &self.shape;
        let k = self.known.get(&sh.key)?.iter().find(|k| k.version == version && k.fixed.iter().all(|(i, t)| sql[sh.lits[*i].start..sh.lits[*i].end] == **t))?;
        let Some(program) = &k.program else { return Some(None) };
        self.values.clear();
        for s in &program.slots {
            let (kind, v) = read(sql, &sh.lits[s.src]);
            if kind != k.kinds[s.src] { return None }
            // a literal that does not convert is reported by binding it properly
            self.values.push(if s.steps.is_empty() { v } else { cook(v, &s.steps).ok()? });
        }
        Some(Some(program.clone()))
    }
    /// Remembers what came of binding the statement whose shape was read last.
    pub fn keep(&mut self, sql: &str, version: u64, slots: &Slots, program: Option<Rc<Program>>, content: &[usize]) {
        let sh = &self.shape;
        let free = |i: usize| program.as_ref().is_some_and(|p| p.slots.iter().any(|s| s.src == i)) && !content.contains(&i);
        let fixed = (0..sh.lits.len()).filter(|i| !free(*i) && program.is_some()).map(|i| (i, sql[sh.lits[i].start..sh.lits[i].end].into())).collect();
        if self.known.len() > 1000 { self.known.clear() }
        let v = self.known.entry(sh.key.clone()).or_default();
        v.retain(|k| k.version == version);
        if v.len() > 8 { v.remove(0); }
        v.push(Known { version, kinds: slots.kinds(), fixed, program });
    }
}

/// A statement ready to run with values for its `?`s. See `Engine::prepare`.
pub struct Prepared { pub(super) deep: bool,
    pub(super) sql: String,
    pub(super) stmt: Stmt,
    /// how many values it takes
    pub params: usize,
    pub(super) plan: RefCell<Option<(u64, Rc<Program>)>>,
}
