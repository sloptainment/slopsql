//! Statements that differ only in their values, such as the ids in a program's queries, share
//! one plan: the values become parameters.
use super::ast::*;
use super::*;
use crate::sqlite::Cell;

/// The values in a statement and where they are in its text.
#[derive(Default)]
pub struct Values { pub at: Vec<(u32, u32)>, pub cells: Vec<Cell> }

/// The plan for statements of one shape.
pub(super) struct Shared { /** values that are part of the plan, as they are written */ fixed: Vec<(usize, Box<str>)>, /** which value each parameter is, and whether with a minus */ order: Vec<(usize, bool)>, prog: Rc<Prog> }
#[derive(Default)]
pub(super) struct Shapes { /** `None`: not worth it */ by: HashMap<Box<[u8]>, Option<Vec<Shared>>>, key: Vec<u8>, v: Values }

/// Takes the values out of a statement, leaving a mark for each. `false`: it is not one that can share a plan.
fn shape(s: &str, key: &mut Vec<u8>, v: &mut Values) -> bool {
    let b = s.as_bytes();
    (v.at.clear(), v.cells.clear(), key.clear());
    if b.len() > 2000 || !matches!(b.first(), Some(b'S' | b's' | b'I' | b'i' | b'U' | b'u' | b'D' | b'd')) { return false }
    let name = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'$' || c > 127;
    let (mut i, mut from) = (0, 0);
    while i < b.len() {
        let c = b[i];
        match c {
            b'0'..=b'9' => {
                let a = i;
                let mut n = 0i64;
                while i < b.len() && b[i].is_ascii_digit() { n = n.wrapping_mul(10).wrapping_add((b[i] - b'0') as i64); i += 1 }
                let mut cell = Cell::Int(n);
                if b.get(i) == Some(&b'.') {
                    i += 1;
                    while i < b.len() && b[i].is_ascii_digit() { i += 1 }
                    let Ok(f) = s[a..i].parse() else { return false };
                    cell = Cell::Real(f);
                }
                if i - a > 18 || i < b.len() && (name(b[i]) || b[i] == b'.') || a > 0 && b[a - 1] == b'.' { return false }
                key.extend_from_slice(&b[from..a]);
                key.push(1 + matches!(cell, Cell::Real(_)) as u8);
                from = i;
                v.at.push((a as u32, i as u32));
                v.cells.push(cell);
            }
            b'\'' => {
                let a = i;
                i += 1;
                let mut twice = false;
                loop {
                    match b.get(i) { None | Some(0) => return false, Some(b'\'') => if b.get(i + 1) == Some(&b'\'') { twice = true; i += 2 } else { break }, _ => i += 1 }
                }
                i += 1;
                let t = &s[a + 1..i - 1];
                key.extend_from_slice(&b[from..a]);
                key.push(3);
                from = i;
                v.at.push((a as u32, i as u32));
                v.cells.push(Cell::Text(if twice { t.replace("''", "'").into_bytes().into() } else { t.as_bytes().into() }));
            }
            b'"' | b'`' | b'[' => { let end = if c == b'[' { b']' } else { c }; match b[i + 1..].iter().position(|x| *x == end) { Some(k) => i += k + 2, None => return false } }
            b'-' if b.get(i + 1) == Some(&b'-') => return false,
            b'/' if b.get(i + 1) == Some(&b'*') => return false,
            b'?' | b':' | b'@' | b'#' | 0..=8 => return false,
            b';' => if b[i + 1..].iter().all(u8::is_ascii_whitespace) { break } else { return false },
            c if name(c) => {
                let a = i;
                while i < b.len() && name(b[i]) { i += 1 }
                if c == b'$' || i - a == 1 && matches!(c, b'x' | b'X') && b.get(i) == Some(&b'\'') { return false }
            }
            _ => i += 1,
        }
    }
    key.extend_from_slice(&b[from..]);
    true
}

/// Turns values into parameters where the plan does not depend on them.
struct Lift<'v> { v: &'v Values, order: Vec<(usize, bool)> }
impl Lift<'_> {
    fn value(&mut self, e: &mut Expr) {
        // `-5` is a number of its own, not something to work out
        let (minus, x) = match &e.k { Ex::Un(Un::Neg, x) if matches!(x.k, Ex::Lit(Cell::Int(_) | Cell::Real(_))) => (true, &**x), _ => (false, &*e) };
        if let Ex::Lit(c) = &x.k { if let Ok(i) = self.v.at.binary_search_by_key(&(x.at.0 as u32), |a| a.0) { if self.v.cells[i] == *c && !self.order.iter().any(|o| o.0 == i) { self.order.push((i, minus)); e.k = Ex::Bind(self.order.len() - 1) } } return }
        match &mut e.k {
            Ex::Un(Un::Neg, x) => self.value(x),
            _ => {}
        }
    }
    fn sum(&mut self, e: &mut Expr) { match &mut e.k { Ex::Bin(Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Concat, a, b) => { self.sum(a); self.sum(b) } _ => self.value(e) } }
    fn test(&mut self, e: &mut Expr) {
        match &mut e.k {
            Ex::Bin(Op::And, a, b) => { self.test(a); self.test(b) }
            Ex::Bin(Op::Eq | Op::Lt | Op::Le | Op::Gt | Op::Ge, a, b) => if matches!(a.k, Ex::Id(..)) { self.value(b) } else if matches!(b.k, Ex::Id(..)) { self.value(a) },
            _ => {}
        }
    }
    fn all(&mut self, s: &mut Stmt) {
        match s {
            Stmt::Select(q) => if let Core::Query(q) = &mut Rc::make_mut(q).first { if let Some(f) = &mut q.filter { self.test(f) } },
            Stmt::Insert(i) => if let Some(q) = &mut i.from { if let Select { first: Core::Values(rows), .. } = Rc::make_mut(q) { if let [r] = &mut rows[..] { for e in r { self.value(e) } } } },
            Stmt::Update(u) => { for (_, e) in &mut u.set { self.sum(e) } if let Some(f) = &mut u.filter { self.test(f) } }
            Stmt::Delete(d) => if let Some(f) = &mut d.filter { self.test(f) },
            _ => {}
        }
    }
}

fn bind(v: &Values, (i, minus): (usize, bool)) -> Cell { match &v.cells[i] { Cell::Int(n) if minus => Cell::Int(-n), Cell::Real(f) if minus => Cell::Real(-f), c => c.clone() } }

impl Conn {
    /// Runs a statement with the plan of another one of its shape, or makes such a plan. `None`: that does not work for it.
    pub(super) fn shared(&mut self, sql: &str) -> Option<Res<Outcome>> {
        if self.partial { return None }
        let mut s = std::mem::take(&mut self.shapes);
        if !shape(sql, &mut s.key, &mut s.v) || s.v.cells.is_empty() { self.shapes = s; return None }
        let fits = |x: &Shared| x.fixed.iter().all(|(i, t)| { let (a, b) = s.v.at[*i]; sql[a as usize..b as usize] == **t });
        let list = s.by.get(&s.key[..]);
        let (p, binds) = match list.and_then(|l| l.as_ref()).and_then(|l| l.iter().find(|x| fits(x))) {
            Some(x) => (x.prog.clone(), x.order.iter().map(|o| bind(&s.v, *o)).collect::<Vec<_>>()),
            // the second statement of a shape makes the plan
            None if list.is_none() => { if s.by.len() > 500 { s.by.clear() } s.by.insert(s.key[..].into(), Some(vec![])); self.shapes = s; return None }
            None if matches!(list, Some(None)) => { self.shapes = s; return None }
            None => {
                let Ok(parse::Parsed { stmt: Some(mut stmt), .. }) = parse::statement(sql, 0) else { self.shapes = s; return None };
                let mut l = Lift { v: &s.v, order: vec![] };
                l.all(&mut stmt);
                let order = l.order;
                // for more than a few rows a plan of its own is worth it
                let p = if order.is_empty() { None } else { self.turn(|c| c.compile(&stmt, sql, None, 0, false, None)).ok().filter(|p| p.gen == self.gen && p.short()) };
                let l = s.by.get_mut(&s.key[..]).expect("seen before");
                let (Some(p), true) = (p, l.as_ref().is_some_and(|l| l.len() < 8)) else { *l = None; self.shapes = s; return None };
                let p = Rc::new(p);
                let binds = order.iter().map(|o| bind(&s.v, *o)).collect();
                let fixed = (0..s.v.at.len()).filter(|i| !order.iter().any(|o| o.0 == *i)).map(|i| (i, sql[s.v.at[i].0 as usize..s.v.at[i].1 as usize].into())).collect();
                s.by.get_mut(&s.key[..]).and_then(|l| l.as_mut()).expect("seen before").push(Shared { fixed, order, prog: p.clone() });
                (p, binds)
            }
        };
        self.shapes = s;
        let r = self.turn(|c| {
            if p.gen == c.gen { c.ready(&p)?; if p.gen == c.gen { return c.run(&p, &binds).map(Some) } }
            Ok(None)
        });
        match r {
            Ok(Some(o)) => Some(Ok(o)),
            // the schema is another one now
            Ok(None) => { self.shapes.by.clear(); None }
            Err(e) => Some(Err(e)),
        }
    }
}
impl Prog {
    /// Does it look up rows by what they are equal to, and no more than that?
    fn short(&self) -> bool {
        match &self.kind { Kind::Select(s) => s.short(), Kind::Insert(_) => true, Kind::Change(c) => c.short() }
    }
}
