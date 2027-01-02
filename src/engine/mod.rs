//! A SQL engine that works in memory and can keep its database in a file (see `store`).
//!
//! Every statement is parsed with the slopsql dialect grammar, lowered to `ast`, bound and typed
//! against the catalog, and run. A failed statement changes nothing.
pub mod ast;
mod bind;
mod exec;
mod func;
mod join;
mod lower;
mod plans;
mod store;
pub mod table;
mod tree;
pub mod value;

use ast::*;
use crate::stack;
use bind::*;
pub use exec::Row;
use exec::{Ctx, Env};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use plans::*;
pub use plans::Prepared;
use store::{Op, Store};
use table::*;
use tree::{Entry, Tree};
use value::*;
pub use value::{Error, Type, Value};

#[derive(Debug)]
pub struct View { /** how many views are in each other here */ level: usize, pub cols: Vec<String>, pub query: Query }
#[derive(Clone, Debug, Default)]
pub struct Db { /** does something in it take a large stack? */ deep: bool, pub tables: BTreeMap<String, Rc<Table>>, pub views: BTreeMap<String, Rc<View>>, /** changes with every change to the schema, and goes back with it */ version: u64 }

#[derive(Debug)]
pub enum Outcome {
    Rows { cols: Rc<[(String, Type)]>, rows: Vec<Row> },
    /// a command tag such as `INSERT 0 3`
    Done(String),
}

#[derive(Default)]
pub struct Engine {
    db: Db,
    /// in a transaction?
    tx: bool,
    /// name, and how long `undo` and `log` were
    saves: Vec<(String, usize, usize)>,
    store: Option<Store>,
    /// what the open transaction has changed, kept only when there is a file to save it to
    log: Vec<Op>,
    /// how to take back what the open transaction, or the current statement, has done
    undo: Vec<Undo>,
    versions: u64,
    plans: Plans,
    /// by name, from PREPARE
    prepared: HashMap<String, Rc<Prepared>>,
    /// bytes of an unfinished commit that `open` found and dropped
    pub dropped: u64,
    /// bind and type-check only; DDL still updates the catalog
    pub check_only: bool,
}

/// A change to take back. Reversing changes costs as much as making them did, where a snapshot
/// would make every statement copy the nodes it touches.
enum Undo {
    /// rows added, from this id on
    Push(Rc<str>, u64),
    Gone(Rc<str>, Rc<Vec<Entry>>),
    /// columns, ids, and the values that were there
    Set(Rc<str>, Rc<[usize]>, Vec<u64>, Vec<Value>),
    Next(Rc<str>, Vec<i64>),
    /// everything as it was before a change to the schema
    All(Db),
}

impl Engine {
    pub fn new() -> Self { Self::default() }
    /// Opens a database file, creating it if needed. Every commit is on disk before its result is returned.
    pub fn open(path: impl AsRef<std::path::Path>) -> Res<Self> {
        let (store, db, dropped) = stack::big(|| Store::open(path.as_ref()))?;
        Ok(Engine { db, store: Some(store), dropped, ..Self::default() })
    }
    /// Does every index hold exactly the rows of its table, in order? For tests.
    #[doc(hidden)]
    pub fn consistent(&self) -> bool {
        (self.tx || self.undo.is_empty()) && self.db.tables.values().all(|t| {
            let mut u = (**t).clone();
            u.rebuild().is_ok() && t.uniques.iter().chain(&t.indexes).zip(u.uniques.iter().chain(&u.indexes)).all(|(a, b)| a.tree.len() == b.tree.len() && a.tree.iter().zip(b.tree.iter()).all(|(x, y)| x.1 == y.1 && Rc::ptr_eq(&x.0, &y.0)))
                && t.rows.iter().zip(t.rows.iter().skip(1)).all(|(x, y)| x.1 < y.1)
        })
    }
    /// Takes over another engine's data, sharing it. For tests.
    #[doc(hidden)]
    pub fn copy_of(&mut self, o: &Engine) { self.db = o.db.clone(); self.versions = o.versions }
    pub fn in_transaction(&self) -> bool { self.tx }

    /// Runs the statement starting at `p`. Returns the offset just past it and what happened.
    pub fn step(&mut self, sql: &str, p: usize) -> (usize, Res<Outcome>) {
        if self.db.deep && !stack::is_big() { return stack::big(|| self.step(sql, p)) }
        let known = if self.check_only { None } else { self.plans.find(sql, p, self.db.version) };
        if let Some(Some(program)) = &known {
            if program.deep && !stack::is_big() { return stack::big(|| self.step(sql, p)) }
            let values = std::mem::take(&mut self.plans.values);
            let r = self.ready().and_then(|_| self.perform(&program.work, &values)).map_err(|e| e.at(p));
            self.plans.values = values;
            return (self.plans.shape.end, r);
        }
        if !stack::is_big() {
            if stack::deep(sql, p) { return stack::big(|| self.step(sql, p)) }
        } else if stack::past(sql, p, 3000, 20_000) {
            return (crate::next_statement(sql, p, &Default::default()), Err(Error::new("54001", "stack depth limit exceeded", Some(p))));
        }
        if let Some(w) = sql[p..].get(..3) { if ["PRE", "EXE", "DEA"].iter().any(|x| w.eq_ignore_ascii_case(x)) { if let Some(r) = self.by_name(sql, p) { return r } } }
        let tree = match crate::mixed(sql, p) {
            Ok(t) => t,
            Err(e) => {
                // valid in one of the full grammars, just not something the engine runs?
                let known = crate::pg::statement(sql, p).map(|t| t.end).ok().or_else(|| crate::ansi_end(sql, p));
                return match known {
                    Some(end) => (end, unsupported::<Outcome>("this statement").map_err(|e| e.at(p))),
                    None => (crate::next_statement(sql, e.pos.max(p), &Default::default()), Err(Error::new("42601", e.message, Some(e.pos)))),
                };
            }
        };
        if let Some(e) = crate::rules::check(sql, &tree).into_iter().find(|e| !e.ansi_only) { return (tree.end, Err(Error::new("42601", e.message, Some(e.pos)))) }
        if let Err(e) = self.ready() { return (tree.end, Err(e)) }
        let r = lower::Lower { sql, t: &tree, args: &[] }.stmt().and_then(|s| {
            if known.is_none() && !self.check_only { self.learn(sql, p, tree.end, &s) }
            // what is made now may be read on a small stack later
            let stays = stack::is_big() && !matches!(s, Stmt::Query(_) | Stmt::Insert { .. } | Stmt::Update { .. } | Stmt::Delete { .. });
            let r = self.logged(s, &sql[p..tree.end]);
            self.db.deep |= stays && r.is_ok() && stack::deep(sql, p);
            r
        }).map_err(|e| e.at(p));
        (tree.end, r)
    }
    fn ready(&self) -> Res<()> { if self.store.as_ref().is_some_and(|s| s.broken) { return err("58030", "an earlier change could not be saved; reopen the database") } Ok(()) }
    /// Makes a plan for the next statement of this shape.
    fn learn(&mut self, sql: &str, p: usize, end: usize, s: &Stmt) {
        if !matches!(s, Stmt::Query(_) | Stmt::Insert { .. } | Stmt::Update { .. } | Stmt::Delete { .. }) { return }
        let mut plans = std::mem::take(&mut self.plans);
        if plans.shape.read(sql, p) && end <= plans.shape.end {
            if let Some(content) = crate::cache::content_used(&plans.shape) {
                let slots = Rc::new(Slots::of(sql, &plans.shape.lits));
                let program = self.compile(s, Some(slots.clone())).ok().map(|work| Rc::new(Program { deep: stack::is_big(), work, slots: slots.take() }));
                plans.keep(sql, self.db.version, &slots, program, &content);
            }
        }
        self.plans = plans;
    }
    /// Prepares one statement, which may have `?` or `$1`, `$2` and so on for values to give later.
    pub fn prepare(&mut self, sql: &str) -> Res<Prepared> {
        if !stack::is_big() && (self.db.deep || stack::deep(sql, 0)) { return stack::big(|| self.prepare(sql)) }
        if stack::past(sql, 0, 3000, 20_000) { return err("54001", "stack depth limit exceeded") }
        // `$n` is read as `?`, in the same place
        let (mut text, mut args, mut b) = (sql.as_bytes().to_vec(), vec![], 0);
        while let Some(&c) = text.get(b) {
            match c {
                b'\'' | b'"' => { b = crate::lex::quoted(sql, b, c).unwrap_or(text.len()); continue }
                b'-' if text[b..].starts_with(b"--") => { b += text[b..].iter().position(|c| *c == b'\n').unwrap_or(text.len() - b); continue }
                b'/' if text[b..].starts_with(b"/*") => { b = crate::lex::comment_end(sql, b).unwrap_or(text.len()); continue }
                b'?' if !text[b..].starts_with(b"??") => args.push((b, args.len())),
                b'$' if b == 0 || !(text[b - 1].is_ascii_alphanumeric() || matches!(text[b - 1], b'_' | b'$' | 128..)) => {
                    let n = text[b + 1..].iter().take_while(|c| c.is_ascii_digit()).count();
                    if n == 0 { if let Some(e) = crate::pg::string(sql, b) { b = e; continue } }
                    else if let Ok(i @ 1..=1000) = sql[b + 1..b + 1 + n].parse::<usize>() { args.push((b, i - 1)); text[b] = b'?'; text[b + 1..b + 1 + n].fill(b' ') }
                }
                _ => {}
            }
            b += 1;
        }
        let params = args.iter().map(|a| a.1 + 1).max().unwrap_or(0);
        if [b'?', b'$'].iter().all(|c| args.iter().any(|a| sql.as_bytes()[a.0] == *c)) { return err("42601", "a statement cannot mix ? and $1") }
        let text = String::from_utf8(text).expect("only ASCII was replaced");
        let tree = crate::mixed_params(&text).map_err(|e| Error::new("42601", e.message, Some(e.pos)))?;
        if let Some(e) = crate::rules::check(&text, &tree).into_iter().find(|e| !e.ansi_only) { return Err(Error::new("42601", e.message, Some(e.pos))) }
        if crate::lex::skip(&text, tree.end, &Default::default()).0 < text.len() { return err("42601", "only one statement can be prepared").map_err(|e| e.at(tree.end)) }
        let stmt = lower::Lower { sql: &text, t: &tree, args: &args }.stmt()?;
        if !matches!(stmt, Stmt::Query(_) | Stmt::Insert { .. } | Stmt::Update { .. } | Stmt::Delete { .. }) && params > 0 { return unsupported("a parameter in this statement") }
        let s = Prepared { deep: stack::is_big(), sql: sql[..tree.end].into(), stmt, params, plan: Default::default() };
        // report mistakes now rather than on the first run
        if matches!(s.stmt, Stmt::Query(_) | Stmt::Insert { .. } | Stmt::Update { .. } | Stmt::Delete { .. }) { self.program(&s)?; }
        Ok(s)
    }
    fn program(&self, s: &Prepared) -> Res<Rc<Program>> {
        let mut plan = s.plan.borrow_mut();
        if let Some((v, p)) = &*plan { if *v == self.db.version { return Ok(p.clone()) } }
        let slots = Rc::new(Slots::default());
        let p = Rc::new(Program { deep: stack::is_big(), work: self.compile(&s.stmt, Some(slots.clone()))?, slots: slots.take() });
        *plan = Some((self.db.version, p.clone()));
        Ok(p)
    }
    /// Runs a prepared statement with these values for its parameters.
    pub fn run_prepared(&mut self, s: &Prepared, values: &[Value]) -> Res<Outcome> {
        self.ready()?;
        if values.len() != s.params { return err("42601", format!("the statement takes {} values but got {}", s.params, values.len())) }
        if !matches!(s.stmt, Stmt::Query(_) | Stmt::Insert { .. } | Stmt::Update { .. } | Stmt::Delete { .. }) { return self.logged(s.stmt.clone(), &s.sql) }
        if !stack::is_big() && (self.db.deep || s.deep) { return stack::big(|| self.run_prepared(s, values)) }
        let p = self.program(s)?;
        let mut room = std::mem::take(&mut self.plans.values);
        room.clear();
        let r = p.slots.iter().try_for_each(|x| { room.push(given(x.src + 1, &values[x.src], &x.steps)?); Ok(()) }).and_then(|_| self.perform(&p.work, &room));
        self.plans.values = room;
        r
    }
    /// PREPARE, EXECUTE and DEALLOCATE, as PostgreSQL writes them.
    fn by_name(&mut self, sql: &str, p: usize) -> Option<(usize, Res<Outcome>)> {
        let t = crate::pg::statement(sql, p).ok()?;
        let (end, text) = (t.end, sql[p..t.end].trim_end_matches(';'));
        let space = |i: usize| crate::lex::skip(text, i, &Default::default()).0;
        let word = |i: usize| -> Option<(String, usize)> {
            let i = space(i);
            let e = if text[i..].starts_with('"') { crate::lex::quoted(text, i, b'"')? } else { crate::lex::word_end(text, i)? };
            Some((crate::rules::normal(&text[i..e]).ok()?, e))
        };
        let (verb, mut i) = word(0)?;
        let (mut name, e) = word(i)?;
        if verb == "DEALLOCATE" && name == "PREPARE" && space(e) < text.len() { (name, i) = word(e)? } else { i = e }
        let i = space(i);
        let run = |s: &mut Self| -> Res<Outcome> {
            match &verb[..] {
                "PREPARE" => {
                    if s.prepared.contains_key(&name) { return err("42P05", format!("prepared statement {name} already exists")) }
                    // the types are optional and only PostgreSQL needs them
                    let mut j = i;
                    if text[j..].starts_with('(') { let mut d = 0; for (k, c) in text[j..].char_indices() { match c { '(' => d += 1, ')' => { d -= 1; if d == 0 { j = space(j + k + 1); break } } _ => {} } } }
                    let from = j + 2; // AS
                    let st = s.prepare(&text[from..]).map_err(|e| { let at = e.pos.map(|q| q + p + from); Error::new(e.code, e.message.clone(), at) })?;
                    s.prepared.insert(name, Rc::new(st));
                    Ok(Outcome::Done("PREPARE".into()))
                }
                "EXECUTE" => {
                    let Some(st) = s.prepared.get(&name).cloned() else { return err("26000", format!("prepared statement {name} does not exist")) };
                    let values = if i < text.len() { match s.step(&format!("VALUES {}", &text[i..]), 0).1? { Outcome::Rows { rows, .. } => rows[0].to_vec(), _ => vec![] } } else { vec![] };
                    s.run_prepared(&st, &values)
                }
                _ => {
                    if name == "ALL" { s.prepared.clear() } else if s.prepared.remove(&name).is_none() { return err("26000", format!("prepared statement {name} does not exist")) }
                    Ok(Outcome::Done("DEALLOCATE".into()))
                }
            }
        };
        if !matches!(&verb[..], "PREPARE" | "EXECUTE" | "DEALLOCATE") { return None }
        if self.check_only { return None }
        Some((end, run(self).map_err(|e| e.at(p))))
    }
    /// Runs a script, stopping at the first error.
    pub fn execute(&mut self, sql: &str) -> Res<Vec<Outcome>> {
        let (mut p, mut out) = (0, vec![]);
        loop {
            p = crate::lex::skip(sql, p, &Default::default()).0;
            if p >= sql.len() { return Ok(out) }
            let (end, r) = self.step(sql, p);
            out.push(r?);
            p = end;
        }
    }

    fn table(&self, n: &str) -> Res<&Rc<Table>> {
        if self.db.views.contains_key(n) { return err("42809", format!("{n} is a view, not a table")) }
        self.db.tables.get(n).map_or_else(|| err("42P01", format!("table {n} does not exist")), Ok)
    }

    /// Runs a statement, noting what it changed, and saves at the end of a transaction.
    fn logged(&mut self, s: Stmt, text: &str) -> Res<Outcome> {
        if self.store.is_none() { return self.run(s) }
        let start = self.log.len();
        let ddl = matches!(s, Stmt::CreateTable { .. } | Stmt::CreateTableAs { .. } | Stmt::CreateView { .. } | Stmt::CreateIndex { .. } | Stmt::Drop { .. } | Stmt::Alter { .. });
        let before = (ddl || matches!(s, Stmt::Truncate(_))).then(|| self.db.clone());
        let r = self.run(s);
        if r.is_err() { self.log.truncate(start); return r }
        if let Some(old) = before {
            let same = |t: &str| old.tables.get(t).zip(self.db.tables.get(t)).is_some_and(|(a, b)| Rc::ptr_eq(a, b));
            let idle = old.tables.len() == self.db.tables.len() && old.tables.keys().all(|t| same(t)) && old.views.len() == self.db.views.len() && old.views.iter().all(|(n, v)| self.db.views.get(n).is_some_and(|w| Rc::ptr_eq(v, w)));
            if ddl && !idle { self.log.push(Op::Ddl(text.into())) }
            for (n, t) in &self.db.tables {
                if old.tables.get(n).is_some_and(|o| Rc::ptr_eq(o, t) || (o.nexts() == t.nexts() && o.rows.same(&t.rows))) { continue }
                self.log.push(t.snapshot(n));
            }
        }
        self.save_log()?;
        r
    }
    /// Binds a statement that reads or changes rows.
    fn compile(&self, s: &Stmt, slots: Option<Rc<Slots>>) -> Res<Work> {
        Ok(match s {
            Stmt::Query(q) => { let p = self.binder(&slots).query(q)?; let h = p.cols.clone().into(); Work::Query(p, h) }
            Stmt::Insert { table, alias, cols, source, conflict, returning, user_value } => Work::Insert(self.insert_plan(table, alias.as_deref(), cols, source, conflict.as_ref(), returning, *user_value, &slots)?),
            Stmt::Update { table, alias, set, from, filter, returning, with } => Work::Change(self.change_plan(table, alias.as_deref(), Some(set), from, filter.as_ref(), returning, with, &slots)?),
            Stmt::Delete { table, alias, using, filter, returning, with } => Work::Change(self.change_plan(table, alias.as_deref(), None, using, filter.as_ref(), returning, with, &slots)?),
            _ => unreachable!("only for statements about rows"),
        })
    }
    fn binder(&self, slots: &Option<Rc<Slots>>) -> Binder<'_> { let mut b = Binder::new(&self.db); b.slots = slots.clone(); b }
    /// Runs a plan, and saves what it changed if it is not part of a transaction.
    fn perform(&mut self, w: &Work, values: &[Value]) -> Res<Outcome> {
        if self.store.is_none() || matches!(w, Work::Query(..)) { return self.carry_out(w, values) }
        let start = self.log.len();
        let r = self.carry_out(w, values);
        if r.is_err() { self.log.truncate(start); return r }
        self.save_log()?;
        r
    }
    fn save_log(&mut self) -> Res<()> {
        if !self.tx && !self.log.is_empty() { let log = std::mem::take(&mut self.log); self.store.as_mut().unwrap().commit(&log)? }
        Ok(())
    }
    fn carry_out(&mut self, w: &Work, values: &[Value]) -> Res<Outcome> {
        let start = self.undo.len();
        let empty = |h: &Heads| Outcome::Rows { cols: h.clone(), rows: vec![] };
        let r = match w {
            Work::Query(p, h) => return Ok(Outcome::Rows { cols: h.clone(), rows: if self.check_only { vec![] } else { Ctx::new(&self.db, values).run(p, &Env::root())? } }),
            Work::Insert(i) if self.check_only => return Ok(i.ret.as_ref().map_or(Outcome::Done("INSERT 0 0".into()), |r| empty(&r.0))),
            Work::Change(c) if self.check_only => return Ok(c.ret.as_ref().map_or(Outcome::Done("CHECKED".into()), |r| empty(&r.0))),
            Work::Insert(i) => self.insert(i, values),
            Work::Change(c) => self.change(c, values),
        };
        if r.is_err() { self.take_back(start) }
        if !self.tx { self.forget() }
        r
    }
    fn forget(&mut self) { for u in self.undo.drain(..) { if let Undo::Gone(_, rows) = u { if let Ok(rows) = Rc::try_unwrap(rows) { tree::release(rows) } } } }
    /// Undoes changes until this many are left.
    fn take_back(&mut self, left: usize) {
        while self.undo.len() > left {
            match self.undo.pop().unwrap() {
                Undo::Push(t, first) => self.edit_table(&t).pop(first),
                Undo::Gone(t, rows) => { let rows = Rc::unwrap_or_clone(rows); self.edit_table(&t).restore(rows) }
                Undo::Set(t, cols, ids, old) => { self.edit_table(&t).set(&cols, &ids, old).expect("the keys were unique before"); }
                Undo::Next(t, next) => for (c, n) in self.edit_table(&t).cols.iter_mut().zip(next) { c.next = n },
                Undo::All(db) => self.db = db,
            }
        }
    }
    fn edit_table(&mut self, t: &str) -> &mut Table { Rc::make_mut(self.db.tables.get_mut(t).expect("a table that is being changed")) }
    fn note(&mut self, op: impl FnOnce() -> Op) { if self.store.is_some() { self.log.push(op()) } }

    fn run(&mut self, s: Stmt) -> Res<Outcome> {
        let done = |t: &str| Ok(Outcome::Done(t.into()));
        // a failed statement takes back its changes to rows; changes to tables go back to a snapshot
        if matches!(s, Stmt::Query(_) | Stmt::Insert { .. } | Stmt::Update { .. } | Stmt::Delete { .. }) { let w = self.compile(&s, None)?; return self.carry_out(&w, &[]) }
        let rows_only = matches!(s, Stmt::Merge { .. });
        let start = self.undo.len();
        let before = (!self.check_only && !rows_only && !matches!(s, Stmt::Begin | Stmt::Commit | Stmt::Rollback(_) | Stmt::Savepoint(_) | Stmt::Release(_))).then(|| self.db.clone());
        let r = match s {
            Stmt::Begin => { if self.tx { return err("25001", "a transaction is already in progress") } self.tx = true; return done("BEGIN") }
            Stmt::Commit => { self.tx = false; self.saves.clear(); self.undo.clear(); return done("COMMIT") }
            Stmt::Rollback(None) => { self.take_back(0); self.tx = false; self.saves.clear(); self.log.clear(); return done("ROLLBACK") }
            Stmt::Rollback(Some(n)) => { let i = self.save(&n)?; self.saves.truncate(i + 1); let (_, undo, log) = self.saves[i]; self.take_back(undo); self.log.truncate(log); return done("ROLLBACK") }
            Stmt::Savepoint(n) => { if !self.tx { return err("25P01", "SAVEPOINT needs a transaction") } self.saves.push((n, self.undo.len(), self.log.len())); return done("SAVEPOINT") }
            Stmt::Release(n) => { let i = self.save(&n)?; self.saves.truncate(i); return done("RELEASE") }
            Stmt::CreateTable { name, cols, constraints, if_not_exists } => self.create_table(name, cols, constraints, if_not_exists).map(|_| Outcome::Done("CREATE TABLE".into())),
            Stmt::CreateTableAs { name, cols, query, data, if_not_exists } => self.create_as(name, cols, query, data, if_not_exists),
            Stmt::CreateView { name, cols, query, replace } => self.create_view(name, cols, query, replace),
            Stmt::CreateIndex { unique, name, table, cols, if_not_exists } => self.create_index(unique, name, table, cols, if_not_exists),
            Stmt::Drop { kind, names, if_exists, cascade } => self.drop_all(kind, names, if_exists, cascade),
            Stmt::Alter { table, action } => self.alter(table, action),
            Stmt::Truncate(t) => self.truncate(&t),
            Stmt::Query(_) | Stmt::Insert { .. } | Stmt::Update { .. } | Stmt::Delete { .. } => unreachable!(),
            Stmt::Merge { table, alias, using, on, whens } => self.merge(&table, alias, &using, &on, &whens),
        };
        if before.is_some() { self.versions += 1; self.db.version = self.versions }
        if let Some(d) = before { if r.is_err() { self.db = d } else if self.tx { self.undo.push(Undo::All(d)) } }
        if r.is_err() && rows_only { self.take_back(start) }
        if !self.tx { self.undo.clear() }
        r
    }
    fn save(&self, n: &str) -> Res<usize> { self.saves.iter().rposition(|s| s.0 == n).map_or_else(|| err("3B001", format!("savepoint {n} does not exist")), Ok) }

    // ---- schema ----

    fn free(&self, n: &str) -> Res<()> { if self.db.tables.contains_key(n) || self.db.views.contains_key(n) { return err("42P07", format!("{n} already exists")) } Ok(()) }
    fn create_table(&mut self, name: String, cols: Vec<Column>, cons: Vec<(Option<String>, Constraint)>, quiet: bool) -> Res<()> {
        if quiet && self.free(&name).is_err() { return Ok(()) }
        self.free(&name)?;
        let mut t = Table::default();
        for c in &cols { t.cols.push(TableCol { name: c.name.clone(), ty: c.ty, default: None, not_null: c.not_null, identity: c.identity, generated: None, next: 1 }) }
        self.db.tables.insert(name.clone(), Rc::new(t));
        for (i, c) in cols.iter().enumerate() {
            if c.identity.is_some() && !c.ty.is_int() { return err("42601", format!("identity column {} must be an integer type", c.name)) }
            let default = c.default.as_ref().map(|d| self.default_expr(d, c.ty)).transpose()?;
            let generated = c.generated.as_ref().map(|g| self.generated(&name, g, c)).transpose()?;
            let t = Rc::make_mut(self.db.tables.get_mut(&name).unwrap());
            t.cols[i].default = default;
            t.cols[i].generated = generated;
        }
        for (l, c) in cons { self.add_constraint(&name, l, c)? }
        Ok(())
    }
    fn default_expr(&self, e: &Expr, t: Type) -> Res<B> { let mut b = Binder::new(&self.db); let x = b.expr(e)?; coerce(x, t, Cast::Assignment).map_err(|x| x.at(e.pos)) }
    fn generated(&self, table: &str, e: &Expr, c: &Column) -> Res<B> {
        let mut b = Binder::new(&self.db);
        b.push_scope(b.table_scope(table, None)?);
        let x = coerce(b.expr(e)?, c.ty, Cast::Assignment).map_err(|x| x.at(e.pos))?;
        let t = &self.db.tables[table];
        let (mut bad, mut plain) = (false, true);
        plain &= walk(&x, &mut |x| if let BK::Ref(0, Src::Row, i) = x.k { bad |= t.cols[i].name == c.name || t.cols[i].generated.is_some() });
        if bad || !plain { return err("42P17", format!("generated column {} cannot use itself, another generated column or a subquery", c.name)).map_err(|x| x.at(e.pos)) }
        Ok(x)
    }
    fn add_constraint(&mut self, table: &str, label: Option<String>, c: Constraint) -> Res<()> {
        let t = self.db.tables[table].clone();
        let taken = |n: &String| t.uniques.iter().any(|u| u.name == *n) || t.checks.iter().any(|c| c.0 == *n) || t.foreign.iter().any(|f| f.name == *n);
        let pick = |base: String| -> Res<String> {
            match &label { Some(l) if taken(l) => err("42710", format!("constraint {l} already exists")), Some(l) => Ok(l.clone()), None => { let mut n = base.clone(); let mut i = 1; while taken(&n) { n = format!("{base}{i}"); i += 1 } Ok(n) } }
        };
        let short = table.rsplit('.').next().unwrap();
        match c {
            Constraint::Unique(cols, primary) => {
                let ix = t.cols(&cols)?;
                if primary && t.uniques.iter().any(|u| u.primary) { return err("42P16", format!("table {table} already has a primary key")) }
                let name = pick(if primary { format!("{short}_PKEY") } else { format!("{short}_{}_KEY", cols.join("_")) })?;
                let t = Rc::make_mut(self.db.tables.get_mut(table).unwrap());
                if primary {
                    for i in &ix {
                        if t.rows.rows().any(|r| r[*i].is_null()) { return err("23502", format!("column {} contains NULLs", t.cols[*i].name)) }
                        t.cols[*i].not_null = true;
                    }
                }
                let mut u = Index::new(name, ix, primary, false);
                u.build(&t.cols, &t.rows, true)?;
                t.uniques.push(u);
                Ok(())
            }
            Constraint::Check(e, _) => {
                let mut b = Binder::new(&self.db);
                b.push_scope(b.table_scope(table, None)?);
                let x = b.bool(&e)?;
                if !walk(&x, &mut |_| {}) { return unsupported("a subquery in CHECK") }
                let mut cols = vec![];
                walk(&x, &mut |x| if let BK::Ref(0, Src::Row, i) = x.k { if !cols.contains(&i) { cols.push(i) } });
                let name = pick(match cols[..] { [i] => format!("{short}_{}_CHECK", t.cols[i].name), _ => format!("{short}_CHECK") })?;
                let cx = Ctx::new(&self.db, &[]);
                for r in t.rows.rows() { if cx.eval(&x, &Env::of(r, None))?.truth() == Some(false) { return err("23514", format!("check constraint {name} is violated by an existing row")) } }
                drop(cx);
                Rc::make_mut(self.db.tables.get_mut(table).unwrap()).checks.push((name, x));
                Ok(())
            }
            Constraint::Foreign(f) => {
                let cols = t.cols(&f.cols)?;
                let p = self.table(&f.table)?.clone();
                let refs = if f.refs.is_empty() { p.uniques.iter().find(|u| u.primary).map(|u| u.cols.clone()).map_or_else(|| err("42704", format!("table {} has no primary key", f.table)), Ok)? } else { p.cols(&f.refs)? };
                if refs.len() != cols.len() { return err("42830", "the number of referencing and referenced columns must be the same") }
                let sorted = |v: &[usize]| { let mut v = v.to_vec(); v.sort(); v };
                if !p.uniques.iter().any(|u| sorted(&u.cols) == sorted(&refs)) { return err("42830", format!("the referenced columns of {} are not a unique constraint", f.table)) }
                for (a, b) in cols.iter().zip(&refs) { if t.cols[*a].ty.common(p.cols[*b].ty).is_none() { return err("42804", format!("foreign key column {} has type {} but references {}", t.cols[*a].name, t.cols[*a].ty, p.cols[*b].ty)) } }
                let name = pick(format!("{short}_{}_FKEY", f.cols.join("_")))?;
                Rc::make_mut(self.db.tables.get_mut(table).unwrap()).foreign.push(Foreign { name, cols, table: f.table, refs, delete: f.delete, update: f.update });
                self.check_parents(table, None)
            }
        }
    }
    fn create_as(&mut self, name: String, names: Vec<String>, q: Query, data: bool, quiet: bool) -> Res<Outcome> {
        if quiet && self.free(&name).is_err() { return Ok(Outcome::Done("CREATE TABLE AS".into())) }
        self.free(&name)?;
        let plan = Binder::new(&self.db).query(&q)?;
        if names.len() > plan.cols.len() { return err("42601", "too many column names") }
        let rows = if data && !self.check_only { Ctx::new(&self.db, &[]).run(&plan, &Env::root())? } else { vec![] };
        let n = rows.len();
        let cols: Vec<TableCol> = plan.cols.iter().enumerate().map(|(i, c)| TableCol { name: names.get(i).unwrap_or(&c.0).clone(), ty: c.1, default: None, not_null: false, identity: None, generated: None, next: 1 }).collect();
        for (i, c) in cols.iter().enumerate() { if cols[..i].iter().any(|d| d.name == c.name) { return err("42701", format!("column {} appears twice", c.name)) } }
        let mut t = Table { cols, ..Table::default() };
        t.fill(rows.into_iter())?;
        self.db.tables.insert(name, Rc::new(t));
        Ok(Outcome::Done(format!("SELECT {n}")))
    }
    fn create_view(&mut self, name: String, cols: Vec<String>, query: Query, replace: bool) -> Res<Outcome> {
        if !(replace && self.db.views.contains_key(&name)) { self.free(&name)? }
        let old = self.db.views.remove(&name);
        let r = Binder::new(&self.db).query(&query).and_then(|p| if cols.len() > p.cols.len() { err("42601", "more column names than columns") } else { Ok(()) });
        if let Err(e) = r { if let Some(o) = old { self.db.views.insert(name, o); } return Err(e) }
        // a name that only looks like that of a view does no harm
        let text = format!("{query:?}");
        let level = 1 + self.db.views.iter().filter(|(n, _)| text.contains(&format!("{n:?}"))).map(|(_, v)| v.level).max().unwrap_or(0);
        self.db.deep |= level > 8;
        self.db.views.insert(name, Rc::new(View { level, cols, query }));
        Ok(Outcome::Done("CREATE VIEW".into()))
    }
    fn create_index(&mut self, unique: bool, name: String, table: String, cols: Option<Vec<String>>, quiet: bool) -> Res<Outcome> {
        let t = self.table(&table)?.clone();
        let ix = cols.as_ref().map(|c| t.cols(c)).transpose()?;
        let name = if name.is_empty() { format!("{table}_{}_IDX", cols.map_or("EXPR".into(), |c| c.join("_"))) } else { name };
        let used = self.db.tables.values().any(|t| t.indexes.iter().any(|i| i.name == name) || t.uniques.iter().any(|u| u.name == name));
        if used { return if quiet { Ok(Outcome::Done("CREATE INDEX".into())) } else { err("42P07", format!("index {name} already exists")) } }
        let t = Rc::make_mut(self.db.tables.get_mut(&table).unwrap());
        let mut u = Index::new(name, ix.unwrap_or_default(), false, true);
        u.build(&t.cols, &t.rows, unique)?;
        if unique { t.uniques.push(u) } else { t.indexes.push(u) }
        Ok(Outcome::Done("CREATE INDEX".into()))
    }
    fn dependents(&self, n: &str) -> Vec<String> { self.db.views.iter().filter(|(_, v)| mentions(&v.query, n)).map(|v| v.0.clone()).collect() }
    fn drop_all(&mut self, kind: &str, names: Vec<String>, quiet: bool, cascade: bool) -> Res<Outcome> {
        for n in &names {
            let known = match kind { "table" => self.db.tables.contains_key(n), "view" => self.db.views.contains_key(n), _ => self.db.tables.values().any(|t| t.indexes.iter().any(|i| i.name == *n) || t.uniques.iter().any(|u| u.index && u.name == *n)) };
            if !known { if quiet { continue } return err("42P01", format!("{kind} {n} does not exist")) }
            if kind == "index" {
                for t in self.db.tables.values_mut() { let t = Rc::make_mut(t); t.indexes.retain(|i| i.name != *n); t.uniques.retain(|u| !(u.index && u.name == *n)) }
                continue;
            }
            let views = self.dependents(n);
            let kids: Vec<String> = if kind == "table" { self.db.tables.iter().filter(|(k, t)| *k != n && !names.contains(k) && t.foreign.iter().any(|f| f.table == *n)).map(|t| t.0.clone()).collect() } else { vec![] };
            if !cascade { if let Some(d) = views.iter().find(|v| !names.contains(v)).or(kids.first()) { return err("2BP01", format!("cannot drop {n} because {d} depends on it (use CASCADE)")) } }
            if kind == "table" { self.db.tables.remove(n); } else { self.db.views.remove(n); }
            for k in kids { Rc::make_mut(self.db.tables.get_mut(&k).unwrap()).foreign.retain(|f| f.table != *n) }
            if cascade { self.drop_all("view", views, true, true)?; }
        }
        Ok(Outcome::Done(format!("DROP {}", kind.to_uppercase())))
    }
    fn alter(&mut self, name: String, a: Alter) -> Res<Outcome> {
        let t = self.table(&name)?.clone();
        match a {
            Alter::Constraint(l, c) => self.add_constraint(&name, l, c)?,
            Alter::Add(c, cons) => {
                if t.col(&c.name).is_ok() { return err("42701", format!("column {} already exists", c.name)) }
                let default = c.default.as_ref().map(|d| self.default_expr(d, c.ty)).transpose()?;
                let m = Rc::make_mut(self.db.tables.get_mut(&name).unwrap());
                m.cols.push(TableCol { name: c.name.clone(), ty: c.ty, default: default.clone(), not_null: c.not_null, identity: c.identity, generated: None, next: 1 });
                let gen = c.generated.as_ref().map(|g| self.generated(&name, g, &c)).transpose()?;
                let mut rows = vec![];
                let cx = Ctx::new(&self.db, &[]);
                for (i, (r, id)) in t.rows.iter().enumerate() {
                    let v = if c.identity.is_some() { Value::Int(i as i64 + 1) } else if let Some(g) = &gen { cx.eval(g, &Env::of(&[r, &[Value::Null][..]].concat(), None))? } else { default.as_ref().map_or(Ok(Value::Null), |d| cx.eval(d, &Env::root()))? };
                    if c.not_null && v.is_null() { return err("23502", format!("column {} contains NULLs", c.name)) }
                    rows.push((r.iter().cloned().chain([v]).collect(), *id));
                }
                drop(cx);
                let m = Rc::make_mut(self.db.tables.get_mut(&name).unwrap());
                let last = m.cols.last_mut().unwrap();
                last.generated = gen;
                last.next = t.rows.len() as i64 + 1;
                m.rows = Tree::from_sorted(rows);
                m.rebuild()?;
                for (l, c) in cons { self.add_constraint(&name, l, c)? }
            }
            Alter::Drop(c, quiet) => {
                let Ok(i) = t.col(&c) else { return if quiet { Ok(Outcome::Done("ALTER TABLE".into())) } else { err("42703", format!("column {c} does not exist")) } };
                if let Some(v) = self.dependents(&name).first() { return err("2BP01", format!("cannot drop a column of {name} because view {v} depends on it")) }
                let uses = |b: &B| { let mut u = false; walk(b, &mut |x| if let BK::Ref(0, Src::Row, k) = x.k { u |= k == i }); u };
                if self.db.tables.values().any(|o| o.foreign.iter().any(|f| f.table == name && f.refs.contains(&i))) { return err("2BP01", format!("cannot drop {c}: a foreign key references it")) }
                if let Some(g) = t.cols.iter().find(|x| x.generated.as_ref().is_some_and(uses)) { return err("2BP01", format!("cannot drop {c}: generated column {} uses it", g.name)) }
                let m = Rc::make_mut(self.db.tables.get_mut(&name).unwrap());
                let mv = |k: usize| k - (k > i) as usize;
                m.uniques.retain(|u| !u.cols.contains(&i));
                m.foreign.retain(|f| !f.cols.contains(&i));
                m.checks.retain(|k| !uses(&k.1));
                m.cols.remove(i);
                // an index that loses a column stays as a name only
                for u in &mut m.indexes { if u.cols.contains(&i) { u.cols.clear() } }
                for u in m.uniques.iter_mut().chain(&mut m.indexes) { u.cols.iter_mut().for_each(|k| *k = mv(*k)) }
                for f in &mut m.foreign { f.cols.iter_mut().for_each(|k| *k = mv(*k)) }
                for k in &mut m.checks { remap(&mut k.1, &mv) }
                for g in &mut m.cols { if let Some(g) = &mut g.generated { remap(g, &mv) } }
                m.map_rows(|r| { let mut v = r.to_vec(); v.remove(i); Ok(v.into()) })?;
                for (_, o) in self.db.tables.iter_mut() { if o.foreign.iter().any(|f| f.table == name) { for f in &mut Rc::make_mut(o).foreign { if f.table == name { f.refs.iter_mut().for_each(|k| *k = mv(*k)) } } } }
            }
            Alter::DropConstraint(c) => {
                let m = Rc::make_mut(self.db.tables.get_mut(&name).unwrap());
                let n = (m.uniques.len(), m.checks.len(), m.foreign.len());
                let u = m.uniques.iter().find(|u| u.name == c).map(|u| u.cols.clone());
                m.uniques.retain(|x| x.name != c);
                m.checks.retain(|x| x.0 != c);
                m.foreign.retain(|x| x.name != c);
                if n == (m.uniques.len(), m.checks.len(), m.foreign.len()) { return err("42704", format!("constraint {c} does not exist")) }
                if u.is_some_and(|u| self.db.tables.values().any(|o| o.foreign.iter().any(|f| f.table == name && f.refs == u))) { return err("2BP01", format!("cannot drop {c}: a foreign key depends on it")) }
            }
            Alter::Rename(to) => {
                self.free(&to)?;
                if let Some(v) = self.dependents(&name).first() { return err("2BP01", format!("cannot rename {name} because view {v} depends on it")) }
                let t = self.db.tables.remove(&name).unwrap();
                self.db.tables.insert(to.clone(), t);
                for o in self.db.tables.values_mut() { if o.foreign.iter().any(|f| f.table == name) { for f in &mut Rc::make_mut(o).foreign { if f.table == name { f.table = to.clone() } } } }
            }
            Alter::RenameColumn(from, to) => {
                let i = t.col(&from)?;
                if t.col(&to).is_ok() { return err("42701", format!("column {to} already exists")) }
                if let Some(v) = self.dependents(&name).first() { return err("2BP01", format!("cannot rename a column of {name} because view {v} depends on it")) }
                Rc::make_mut(self.db.tables.get_mut(&name).unwrap()).cols[i].name = to;
            }
            Alter::Default(c, d) => { let i = t.col(&c)?; let d = d.map(|d| self.default_expr(&d, t.cols[i].ty)).transpose()?; Rc::make_mut(self.db.tables.get_mut(&name).unwrap()).cols[i].default = d }
            Alter::NotNull(c, on) => {
                let i = t.col(&c)?;
                if on && t.rows.rows().any(|r| r[i].is_null()) { return err("23502", format!("column {c} contains NULLs")) }
                if !on && t.uniques.iter().any(|u| u.primary && u.cols.contains(&i)) { return err("42P16", format!("column {c} is in the primary key")) }
                Rc::make_mut(self.db.tables.get_mut(&name).unwrap()).cols[i].not_null = on;
            }
            Alter::Type(c, ty) => {
                let i = t.col(&c)?;
                let from = t.cols[i].ty;
                if !can_cast(from, ty, Cast::Assignment) { return err("42804", format!("column {c} cannot be cast to {ty} automatically")) }
                let touched = |b: &B| { let mut u = false; walk(b, &mut |x| if let BK::Ref(0, Src::Row, k) = x.k { u |= k == i }); u };
                if t.checks.iter().any(|k| touched(&k.1)) || t.cols.iter().any(|g| g.generated.as_ref().is_some_and(touched)) || !self.dependents(&name).is_empty() { return unsupported("changing the type of a column used by a CHECK, generated column or view") }
                let m = Rc::make_mut(self.db.tables.get_mut(&name).unwrap());
                m.cols[i].ty = ty;
                if let Some(d) = m.cols[i].default.take() { m.cols[i].default = Some(coerce(d, ty, Cast::Assignment)?) }
                m.map_rows(|r| { let mut v = r.to_vec(); v[i] = cast(v[i].clone(), from, ty, Cast::Assignment)?; Ok(v.into()) })?;
            }
        }
        Ok(Outcome::Done("ALTER TABLE".into()))
    }
    fn truncate(&mut self, n: &str) -> Res<Outcome> {
        self.table(n)?;
        if let Some((k, _)) = self.db.tables.iter().find(|(k, t)| *k != n && t.foreign.iter().any(|f| f.table == n)) { return err("0A000", format!("cannot truncate {n}: {k} references it")) }
        let t = Rc::make_mut(self.db.tables.get_mut(n).unwrap());
        t.rows = Tree::default();
        t.rebuild()?;
        Ok(Outcome::Done("TRUNCATE TABLE".into()))
    }

    // ---- data ----

    /// Every non-null foreign key of these rows (or all rows) must have a parent.
    fn check_parents(&self, table: &str, rows: Option<&[Row]>) -> Res<()> {
        let t = &self.db.tables[table];
        for f in &t.foreign {
            let p = &self.db.tables[&f.table];
            let missing = || err("23503", format!("foreign key {} violated: no matching row in {}", f.name, f.table));
            let all: Vec<Row>;
            let rows = match rows { Some(r) => r, None => { all = t.rows.rows().cloned().collect(); &all } };
            let same = f.cols.iter().zip(&f.refs).all(|(a, b)| t.cols[*a].ty == p.cols[*b].ty);
            if let (true, Some(ix)) = (same, p.uniques.iter().find(|u| u.cols == f.refs)) {
                for r in rows { if !f.cols.iter().any(|c| r[*c].is_null()) && ix.first(|i| &r[f.cols[i]]).is_none() { return missing() } }
                continue;
            }
            for r in rows {
                let Some(k) = key_of(r, &f.cols) else { continue };
                let k = Key(k.0.into_iter().zip(f.cols.iter().zip(&f.refs)).map(|(v, (a, b))| cast(v, t.cols[*a].ty, p.cols[*b].ty, Cast::Explicit)).collect::<Res<_>>()?);
                if p.matching(&f.refs, &k).is_empty() { return missing() }
            }
        }
        Ok(())
    }
    fn check_row(cx: &Ctx, t: &Table, r: &[Value]) -> Res<()> {
        for (c, v) in t.cols.iter().zip(r) { if c.not_null && v.is_null() { return err("23502", format!("column {} must not be NULL", c.name)) } }
        for (n, b) in &t.checks { if cx.eval(b, &Env::of(r, None))?.truth() == Some(false) { return err("23514", format!("check constraint {n} violated")) } }
        Ok(())
    }
    fn generate(cx: &Ctx, t: &Table, r: &mut [Value]) -> Res<()> {
        for i in 0..t.cols.len() { if let Some(g) = &t.cols[i].generated { let v = cx.eval(g, &Env::of(r, None))?; r[i] = v } }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    fn insert_plan(&self, name: &str, alias: Option<&str>, cols: &[String], source: &Source, conflict: Option<&Conflict>, returning: &[Item], user_value: bool, slots: &Option<Rc<Slots>>) -> Res<InsertPlan> {
        let t = self.table(name)?;
        let mut ix: Vec<usize> = if cols.is_empty() { (0..t.cols.len()).collect() } else { t.cols(cols)? };
        let count = |n: usize| -> Res<()> { if n > ix.len() || (n < ix.len() && !cols.is_empty()) { return err("42601", format!("INSERT has {} target columns but {n} values", ix.len())) } Ok(()) };
        let guard = |i: usize| -> Res<()> {
            if t.cols[i].generated.is_some() || (t.cols[i].identity == Some(true) && !user_value) { return err("428C9", format!("column {} is generated and only accepts DEFAULT", t.cols[i].name)) }
            Ok(())
        };
        let supply = match source {
            Source::Defaults => Supply::Defaults,
            Source::Query(Query { body: Body::Values(rows), with, order, limit: None, offset: None, .. }) if with.is_empty() && order.is_empty() => {
                let mut b = self.binder(slots);
                Supply::Rows(rows.iter().map(|r| {
                    count(r.len())?;
                    r.iter().zip(&ix).map(|(e, i)| {
                        if matches!(e.kind, ExprKind::Default) { return Ok(None) }
                        guard(*i).map_err(|x| x.at(e.pos))?;
                        let c = &t.cols[*i];
                        let x = b.expr(e)?;
                        coerce(x, c.ty, Cast::Assignment).map(Some).map_err(|x| if x.code == "42804" { let m = format!("column {}: {}", c.name, x.message); x.saying(m) } else { x }.at(e.pos))
                    }).collect()
                }).collect::<Res<_>>()?)
            }
            Source::Query(q) => {
                let mut b = self.binder(slots);
                b.want = Some(ix.iter().map(|i| t.cols[*i].ty).collect());
                let p = b.query(q)?;
                let width = p.cols.len();
                count(width)?;
                for i in &ix[..width] { guard(*i)? }
                let types: Vec<Type> = ix[..width].iter().map(|i| t.cols[*i].ty).collect();
                let whole = width == t.cols.len() && ix.iter().copied().eq(0..width);
                let p = recast_how(p, &types, Cast::Assignment)?;
                ix.truncate(width);
                Supply::Query(p, whole)
            }
        };
        // ON CONFLICT
        let target = conflict.map(|c| -> Res<Vec<usize>> {
            if c.cols.is_empty() { return if c.update.is_some() { err("42601", "ON CONFLICT DO UPDATE needs a conflict target") } else { Ok((0..t.uniques.len()).collect()) } }
            let mut want = t.cols(&c.cols)?;
            want.sort();
            t.uniques.iter().position(|u| { let mut v = u.cols.clone(); v.sort(); v == want }).map_or_else(|| err("42P10", "there is no unique constraint matching the ON CONFLICT columns"), |i| Ok(vec![i]))
        }).transpose()?;
        let scope = self.binder(slots).table_scope(name, alias)?;
        let update = match conflict.and_then(|c| c.update.as_ref()) {
            Some((set, filter)) => {
                let mut b = self.binder(slots);
                let mut s = scope.clone();
                let ex = b.table_scope(name, Some("EXCLUDED"))?;
                let n = s.cols.len();
                s.cols.extend(ex.cols);
                s.star.extend(n..2 * n);
                // unqualified names mean the existing row
                for c in &mut s.cols[n..] { c.merged = true }
                b.push_scope(s);
                Some((self.assignments(&mut b, t, set)?, filter.as_ref().map(|f| b.bool(f)).transpose()?))
            }
            None => None,
        };
        let ret = self.returning(returning, scope, slots)?;
        let full = ix.iter().copied().eq(0..t.cols.len()) && matches!(&supply, Supply::Rows(r) if r.iter().all(|r| r.len() == ix.len() && r.iter().all(Option::is_some)));
        Ok(InsertPlan { table: name.into(), full, ix, supply, target, update, ret })
    }
    fn insert(&mut self, plan: &InsertPlan, values: &[Value]) -> Res<Outcome> {
        let InsertPlan { table: name, full, ix, target, update, ret, .. } = plan;
        let mark = self.undo.len();
        let t = self.table(name)?;
        let cx = Ctx::new(&self.db, values);
        let root = Env::root();
        // what each row supplies: None means the column's default
        let mut given: Vec<Vec<Option<Value>>> = vec![];
        let mut fresh: Vec<Row> = vec![];
        match &plan.supply {
            Supply::Defaults => given.push(vec![]),
            Supply::Rows(rows) if *full => {
                fresh.reserve_exact(rows.len());
                for r in rows { fresh.push(exec::make_row(r.len(), |i| cx.eval(r[i].as_ref().expect("a full row"), &root))?) }
            }
            Supply::Rows(rows) => given = rows.iter().map(|r| r.iter().map(|b| b.as_ref().map(|b| cx.eval(b, &root)).transpose()).collect()).collect::<Res<_>>()?,
            Supply::Query(p, all) => { let rows = cx.run(p, &root)?; if *all { fresh = rows } else { given = rows.into_iter().map(|r| r.iter().cloned().map(Some).collect()).collect() } }
        }
        for r in &fresh { Self::check_row(&cx, t, r)? }
        let mut next: Option<Vec<i64>> = t.cols.iter().any(|c| c.identity.is_some()).then(|| t.nexts());
        for g in given {
            let mut r: Vec<Value> = vec![Value::Null; t.cols.len()];
            let mut set = vec![false; t.cols.len()];
            for (i, v) in ix.iter().zip(g) { if let Some(v) = v { r[*i] = v; set[*i] = true } }
            for (i, c) in t.cols.iter().enumerate() {
                if set[i] || c.generated.is_some() { continue }
                if c.identity.is_some() { let n = &mut next.as_mut().unwrap()[i]; r[i] = check_int(Some(*n), c.ty)?; *n += 1 } else if let Some(d) = &c.default { r[i] = cx.eval(d, &root)? }
            }
            Self::generate(&cx, t, &mut r)?;
            Self::check_row(&cx, t, &r)?;
            fresh.push(r.into());
        }
        drop(cx);
        let start = t.next_id();
        let (parents, selfish) = (!t.foreign.is_empty(), t.foreign.iter().any(|f| f.table == **name));
        let mut n = fresh.len();
        let mut changed: Vec<Row> = vec![];
        if target.is_none() {
            // parents in other tables can be checked before the rows go in; a clash is still reported first
            let fk = if parents && !selfish { self.check_parents(name, Some(&fresh)) } else { Ok(()) };
            if self.store.is_some() { self.log.push(Op::Push(name.to_string(), fresh.clone())) }
            if selfish || ret.is_some() { changed = fresh.clone() }
            let m = self.edit_table(name);
            // in bulk if nothing clashes; otherwise one by one, to report the first clash
            let left = if fresh.len() >= 16 { m.push_all(fresh).err() } else { Some(fresh) };
            let mut clash = None;
            for r in left.into_iter().flatten() {
                m.hurry(&r, m.next_id());
                if let Some(u) = m.uniques.iter().find(|u| u.clash(&r).is_some()) { clash = Some(duplicate(&u.name)); break }
                m.push(r);
            }
            self.undo.push(Undo::Push(name.clone(), start));
            if let Some(e) = clash { return e }
            fk?;
            if selfish { self.check_parents(name, Some(&changed))? }
        } else {
            let mut touched: HashSet<u64> = HashSet::new();
            let target = target.as_ref().unwrap();
            for r in fresh {
                let m = self.edit_table(name);
                if let Some(at) = target.iter().find_map(|i| m.uniques[*i].clash(&r)).map(|x| x.1) {
                    let Some((set, filter)) = update else { continue };
                    if !touched.insert(at) || at >= start { return err("21000", "ON CONFLICT DO UPDATE cannot change the same row twice") }
                    let old = m.get(at).unwrap().clone();
                    let both: Vec<Value> = old.iter().chain(r.iter()).cloned().collect();
                    let cx = Ctx::new(&self.db, values);
                    let e = Env::of(&both, None);
                    if let Some(f) = filter { if cx.eval(f, &e)?.truth() != Some(true) { continue } }
                    let t = &self.db.tables[&**name];
                    let mut new = old.to_vec();
                    for (i, b) in set { new[*i] = cx.eval(b, &e)? }
                    Self::generate(&cx, t, &mut new)?;
                    Self::check_row(&cx, t, &new)?;
                    drop((cx, old));
                    let all: Rc<[usize]> = (0..new.len()).collect();
                    changed.push(new.clone().into());
                    self.edit(name, &[], &all, vec![at], new)?;
                    continue;
                }
                if let Some(u) = m.uniques.iter().find(|u| u.clash(&r).is_some()) { return duplicate(&u.name) }
                let id = m.next_id();
                m.push(r.clone());
                // one record for a run of them, but never the previous statement's
                if self.undo.len() == mark || !matches!(self.undo.last(), Some(Undo::Push(t, _)) if t == name) { self.undo.push(Undo::Push(name.clone(), id)) }
                self.note(|| Op::Push(name.to_string(), vec![r.clone()]));
                changed.push(r);
            }
            n = changed.len();
            self.check_parents(name, Some(&changed))?;
        }
        if let Some(next) = next {
            let t = self.edit_table(name);
            let was = t.nexts();
            if was != next {
                for (c, n) in t.cols.iter_mut().zip(&next) { c.next = *n }
                self.note(|| Op::Next(name.to_string(), next));
                self.undo.push(Undo::Next(name.clone(), was));
            }
        }
        self.finish(ret.as_ref(), changed, tag("INSERT 0 ", n), values)
    }

    fn returning(&self, items: &[Item], scope: Scope, slots: &Option<Rc<Slots>>) -> Res<Option<(Heads, Plan)>> {
        if items.is_empty() { return Ok(None) }
        // RETURNING is a select list over the changed rows
        let mut b = self.binder(slots);
        let n = scope.cols.len();
        let p = b.returning(items, scope)?;
        debug_assert!(n > 0);
        Ok(Some((p.cols.clone().into(), p)))
    }
    fn finish(&self, ret: Option<&(Heads, Plan)>, rows: Vec<Row>, tag: String, values: &[Value]) -> Res<Outcome> {
        let Some((cols, plan)) = ret else { return Ok(Outcome::Done(tag)) };
        let Node::Select(s) = &plan.body else { unreachable!() };
        let cx = Ctx::new(&self.db, values);
        let rows = rows.iter().map(|r| s.proj.iter().map(|b| cx.eval(b, &Env::of(r, None))).collect()).collect::<Res<_>>()?;
        Ok(Outcome::Rows { cols: cols.clone(), rows })
    }

    /// (column, value) pairs for SET, bound in the binder's current scope.
    fn assignments(&self, b: &mut Binder, t: &Table, set: &[Assign]) -> Res<Vec<(usize, B)>> {
        let mut out: Vec<(usize, B)> = vec![];
        for a in set {
            let cols = t.cols(&a.cols).map_err(|e| e.at(a.pos))?;
            let vals: Vec<Expr> = match (&a.value.kind, cols.len()) {
                (_, 1) => vec![a.value.clone()],
                (ExprKind::Row(v), n) if v.len() == n => v.clone(),
                (ExprKind::Scalar(q), n) => {
                    for (i, c) in cols.iter().enumerate() { let x = b.sub_column(q, i, n)?; out.push((*c, coerce(x, t.cols[*c].ty, Cast::Assignment).map_err(|e| e.at(a.pos))?)) }
                    continue;
                }
                _ => return err("42601", format!("{} columns assigned from a different number of values", cols.len())).map_err(|e| e.at(a.pos)),
            };
            for (c, v) in cols.iter().zip(vals) {
                let col = &t.cols[*c];
                if matches!(v.kind, ExprKind::Default) {
                    if col.generated.is_none() { out.push((*c, col.default.clone().unwrap_or(B { ty: col.ty, k: BK::Const(Value::Null) }))) }
                    continue;
                }
                if col.generated.is_some() || col.identity == Some(true) { return err("428C9", format!("column {} is generated and can only be set to DEFAULT", col.name)).map_err(|e| e.at(a.pos)) }
                let x = b.expr(&v)?;
                out.push((*c, coerce(x, col.ty, Cast::Assignment).map_err(|x| { let m = format!("column {}: {}", col.name, x.message); x.saying(m).at(v.pos) })?));
            }
        }
        for (i, a) in out.iter().enumerate() { if out[..i].iter().any(|x| x.0 == a.0) { return err("42601", format!("column {} is set twice", t.cols[a.0].name)) } }
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    fn change_plan(&self, name: &str, alias: Option<&str>, set: Option<&Vec<Assign>>, from: &[From], filter: Option<&Expr>, returning: &[Item], with: &[Cte], slots: &Option<Rc<Slots>>) -> Res<ChangePlan> {
        let t = self.table(name)?;
        let mut b = self.binder(slots);
        let ctes = b.with(with, true)?;
        // target columns, then the target's row number, then FROM / USING
        let (plan, scope) = b.target(name, alias, from)?;
        b.push_scope(scope.clone());
        let filter = filter.map(|f| b.bool(f)).transpose()?;
        let mut set = set.map(|s| self.assignments(&mut b, t, s)).transpose()?;
        if let Some(s) = &mut set { s.sort_by_key(|x| x.0) }
        let checks = !t.checks.is_empty() || t.cols.iter().any(|c| c.generated.is_some());
        let cols = (0..t.cols.len()).filter(|i| set.as_ref().is_some_and(|s| s.iter().any(|x| x.0 == *i) || t.cols[*i].generated.is_some())).collect();
        let (from, filter) = with_filter(plan, filter);
        let ret = self.returning(returning, scope, slots)?;
        Ok(ChangePlan { table: name.into(), ctes, from, filter, set, cols, checks, ret })
    }
    fn change(&mut self, plan: &ChangePlan, values: &[Value]) -> Res<Outcome> {
        let ChangePlan { table: name, ctes, from, filter, set, cols, checks, ret } = plan;
        let t = self.table(name)?;
        let cx = Ctx::new(&self.db, values);
        let (mut ids, mut vals, mut shown) = (vec![], vec![], vec![]);
        // the row, if there is one
        let mut hold: Option<Row> = None;
        // the new values of one row, which `e` starts with
        let new = |e: &Env, s: &[(usize, B)], vals: &mut Vec<Value>, show: Option<&mut Vec<Value>>| -> Res<()> {
            if !checks && show.is_none() {
                for (i, b) in s {
                    let v = cx.eval(b, e)?;
                    if v.is_null() && t.cols[*i].not_null { return err("23502", format!("column {} must not be NULL", t.cols[*i].name)) }
                    vals.push(v);
                }
                return Ok(());
            }
            let mut v = e.row[..t.cols.len()].to_vec();
            for (i, b) in s { v[*i] = cx.eval(b, e)? }
            Self::generate(&cx, t, &mut v)?;
            Self::check_row(&cx, t, &v)?;
            vals.extend(cols.iter().map(|c| v[*c].clone()));
            if let Some(w) = show { *w = v }
            Ok(())
        };
        match from {
            FromPlan::Scan { tests, .. } if ctes.is_empty() && ret.is_none() => cx.scan_each(t, tests, &Env::root(), |r, id| {
                let e = Env::of(r, None);
                if let Some(f) = filter { if cx.eval(f, &e)?.truth() != Some(true) { return Ok(()) } }
                if let Some(s) = set { new(&e, s, &mut vals, None)? }
                if set.is_none() && ids.is_empty() { t.hurry(r, id) }
                if set.is_some() { hold = if ids.is_empty() { Some(r.clone()) } else { None } }
                ids.push(id);
                Ok(())
            })?,
            _ => {
                cx.ctes(ctes, &Env::root())?;
                let n = t.cols.len();
                let mut seen = HashSet::new();
                for r in cx.from(from, &Env::root())? {
                    let e = Env::of(&r, None);
                    if let Some(f) = filter { if cx.eval(f, &e)?.truth() != Some(true) { continue } }
                    let at = r[n].int() as u64;
                    if !seen.insert(at) { continue }
                    let mut v = vec![];
                    if let Some(s) = set { new(&e, s, &mut vals, ret.is_some().then_some(&mut v))? }
                    if ret.is_some() { shown.push(if set.is_some() { v.iter().chain(&r[n..]).cloned().collect() } else { r.clone() }) }
                    ids.push(at);
                }
            }
        }
        drop(cx);
        let k = ids.len();
        if let (Some(r), [id]) = (hold, &ids[..]) {
            if let Some(old) = self.edit_table(name).poke_one(&r, *id, cols, &mut vals) {
                if self.store.is_some() { self.log.push(Op::Edit(name.to_string(), vec![(*id, Some(r))])) }
                self.undo.push(Undo::Set(name.clone(), cols.clone(), ids, old));
                return self.finish(ret.as_ref(), shown, "UPDATE 1".into(), values);
            }
        }
        if k > 0 { if set.is_some() { self.edit(name, &[], cols, ids, vals)? } else { self.edit(name, &ids, cols, vec![], vec![])? } }
        self.finish(ret.as_ref(), shown, tag(if set.is_some() { "UPDATE " } else { "DELETE " }, k), values)
    }
    /// Removes the rows in `gone`, writes `vals` into `cols` of the rows in `ids`, and sees to the
    /// foreign keys on both sides.
    fn edit(&mut self, name: &Rc<str>, gone: &[u64], cols: &Rc<[usize]>, ids: Vec<u64>, vals: Vec<Value>) -> Res<()> {
        let m = self.edit_table(name);
        let removed = Rc::new(if gone.is_empty() { vec![] } else { m.remove(gone) });
        let old = if ids.is_empty() { Ok(vec![]) } else { m.set(cols, &ids, vals) };
        let parents = m.foreign.iter().any(|f| f.cols.iter().any(|c| cols.contains(c)));
        if !removed.is_empty() { self.undo.push(Undo::Gone(name.clone(), removed.clone())) }
        let old = old?;
        if self.store.is_some() {
            let t = &self.db.tables[&**name];
            let edits = gone.iter().map(|i| (*i, None)).chain(ids.iter().map(|i| (*i, t.get(*i).cloned()))).collect();
            self.log.push(Op::Edit(name.to_string(), edits));
        }
        // children first: a cascade may be what makes the new state valid
        let kids: Vec<(Rc<str>, Foreign)> = self.db.tables.iter().flat_map(|(k, t)| t.foreign.iter().filter(|f| f.table == **name && (!removed.is_empty() || f.refs.iter().any(|c| cols.contains(c)))).map(|f| (k.as_str().into(), f.clone()))).collect();
        let was: Vec<Row> = if kids.is_empty() { vec![] } else {
            let t = &self.db.tables[&**name];
            ids.iter().zip(old.chunks(cols.len().max(1))).map(|(i, o)| { let mut r = t.get(*i).unwrap().to_vec(); for (c, v) in cols.iter().zip(o) { r[*c] = v.clone() } r.into() }).collect()
        };
        let set = self.undo.len();
        if !ids.is_empty() { self.undo.push(Undo::Set(name.clone(), cols.clone(), ids, old)) }
        for (kid, f) in kids {
            let p = &self.db.tables[&**name];
            let mut moved: HashMap<Key, Option<Vec<Value>>> = HashMap::new();
            for (r, _) in removed.iter() { if let Some(k) = key_of(r, &f.refs) { if p.matching(&f.refs, &k).is_empty() { moved.insert(k, None); } } }
            if let Some(Undo::Set(_, _, ids, _)) = self.undo.get(set) {
                for (i, r) in ids.iter().zip(&was) {
                    let (Some(k), new) = (key_of(r, &f.refs), p.get(*i).unwrap()) else { continue };
                    if key_of(new, &f.refs).as_ref() == Some(&k) || !p.matching(&f.refs, &k).is_empty() { continue }
                    moved.insert(k, Some(f.refs.iter().map(|c| new[*c].clone()).collect()));
                }
            }
            if moved.is_empty() { continue }
            let c = self.db.tables[&*kid].clone();
            let (mut gone, mut ids, mut vals) = (vec![], vec![], vec![]);
            // with an index on the foreign key and equal types, look the children up
            let by_key = moved.len() < c.rows.len() / 4 && c.uniques.iter().chain(&c.indexes).any(|u| u.order(&f.cols).is_some()) && f.cols.iter().zip(&f.refs).all(|(a, b)| c.cols[*a].ty == p.cols[*b].ty);
            let rows: Vec<Entry> = if by_key { let mut v: Vec<Entry> = moved.keys().flat_map(|k| c.matching(&f.cols, k)).collect(); v.sort_by_key(|x| x.1); v } else { c.rows.iter().cloned().collect() };
            let cx = Ctx::new(&self.db, &[]);
            for (r, i) in &rows {
                let Some(k) = key_of(r, &f.cols) else { continue };
                let k = Key(k.0.into_iter().zip(f.cols.iter().zip(&f.refs)).map(|(v, (a, b))| cast(v, c.cols[*a].ty, p.cols[*b].ty, Cast::Explicit)).collect::<Res<_>>()?);
                let Some(to) = moved.get(&k) else { continue };
                let act = if to.is_some() { f.update } else { f.delete };
                let mut v = r.to_vec();
                match (act, to) {
                    (Action::NoAction | Action::Restrict, _) => return err("23503", format!("foreign key {} violated: {kid} still references this row of {name}", f.name)),
                    (Action::Cascade, None) => { gone.push(*i); continue }
                    (Action::Cascade, Some(n)) => for (c, x) in f.cols.iter().zip(n) { v[*c] = x.clone() },
                    (Action::SetNull, _) => for c in &f.cols { v[*c] = Value::Null },
                    (Action::SetDefault, _) => for k in &f.cols { v[*k] = c.cols[*k].default.as_ref().map_or(Ok(Value::Null), |d| cx.eval(d, &Env::root()))? },
                }
                Self::generate(&cx, &c, &mut v)?;
                Self::check_row(&cx, &c, &v)?;
                ids.push(*i);
                vals.extend(v);
            }
            drop(cx);
            let all: Rc<[usize]> = (0..c.cols.len()).collect();
            drop((c, rows));
            if !gone.is_empty() || !ids.is_empty() { self.edit(&kid, &gone, &all, ids, vals)? }
        }
        if parents {
            if let Some(Undo::Set(_, _, ids, _)) = self.undo.get(set) {
                let t = &self.db.tables[&**name];
                // a cascade may have removed some of them
                let rows: Vec<Row> = ids.iter().filter_map(|i| t.get(*i).cloned()).collect();
                self.check_parents(name, Some(&rows))?;
            }
        }
        Ok(())
    }

    fn merge(&mut self, name: &str, alias: Option<String>, using: &From, on: &Expr, whens: &[(bool, Option<Expr>, MergeAct)]) -> Res<Outcome> {
        let t = self.table(name)?.clone();
        enum Act { Update(Vec<(usize, B)>), Delete, Insert(Vec<usize>, Vec<Option<B>>) }
        let mut b = Binder::new(&self.db);
        let (plan, scope, at) = b.merge_source(name, alias.as_deref(), using, on)?;
        b.push_scope(scope);
        let mut acts = vec![];
        for (matched, cond, act) in whens {
            let cond = cond.as_ref().map(|c| b.bool(c)).transpose()?;
            acts.push((*matched, cond, match act {
                MergeAct::Delete => Act::Delete,
                MergeAct::Update(s) => Act::Update(self.assignments(&mut b, &t, s)?),
                MergeAct::Insert(cols, vals) => {
                    let ix = if cols.is_empty() { (0..t.cols.len()).collect() } else { t.cols(cols)? };
                    if ix.len() != vals.len() { return err("42601", format!("INSERT has {} target columns but {} values", ix.len(), vals.len())) }
                    let v = ix.iter().zip(vals).map(|(i, e)| if matches!(e.kind, ExprKind::Default) { Ok(None) } else { let x = b.expr(e)?; coerce(x, t.cols[*i].ty, Cast::Assignment).map(Some).map_err(|x| x.at(e.pos)) }).collect::<Res<_>>()?;
                    Act::Insert(ix, v)
                }
            }));
        }
        if self.check_only { return Ok(Outcome::Done("CHECKED".into())) }
        let cx = Ctx::new(&self.db, &[]);
        let n = t.cols.len();
        let (mut gone, mut ids, mut new, mut fresh, mut seen) = (vec![], vec![], vec![], vec![], HashSet::new());
        for r in cx.from(&plan, &Env::root())? {
            let e = Env::of(&r, None);
            let matched = !r[at].is_null();
            for (m, c, a) in &acts {
                if *m != matched { continue }
                if let Some(c) = c { if cx.eval(c, &e)?.truth() != Some(true) { continue } }
                if matched && !seen.insert(r[at].int()) { return err("21000", "MERGE cannot change the same row twice") }
                match a {
                    Act::Delete => gone.push(r[at].int() as u64),
                    Act::Update(s) => {
                        let mut v = r[at - n..at].to_vec();
                        for (i, b) in s { v[*i] = cx.eval(b, &e)? }
                        Self::generate(&cx, &t, &mut v)?;
                        Self::check_row(&cx, &t, &v)?;
                        ids.push(r[at].int() as u64);
                        new.extend(v);
                    }
                    Act::Insert(ix, vals) => {
                        let v = vals.iter().map(|b| b.as_ref().map(|b| cx.eval(b, &e)).transpose()).collect::<Res<Vec<_>>>()?;
                        fresh.push((ix.clone(), v));
                    }
                }
                break;
            }
        }
        drop(cx);
        let heads: Vec<(String, Type)> = t.cols.iter().map(|c| (c.name.clone(), c.ty)).collect();
        drop(t);
        let count = gone.len() + ids.len() + fresh.len();
        let (name, all): (Rc<str>, Rc<[usize]>) = (name.into(), (0..n).collect());
        if !gone.is_empty() || !ids.is_empty() { self.edit(&name, &gone, &all, ids, new)? }
        for (ix, v) in fresh {
            let row = v.into_iter().zip(&ix).map(|(v, i)| v.map(|v| B { ty: heads[*i].1, k: BK::Const(v) })).collect();
            self.insert(&InsertPlan { table: name.clone(), full: false, ix, supply: Supply::Rows(vec![row]), target: None, update: None, ret: None }, &[])?;
        }
        Ok(Outcome::Done(format!("MERGE {count}")))
    }
}

/// A command tag with a count.
fn tag(verb: &str, n: usize) -> String {
    let mut s = String::with_capacity(16);
    s.push_str(verb);
    if n < 10 { s.push((b'0' + n as u8) as char) } else { s.push_str(&n.to_string()) }
    s
}

/// Type-checks a script against the catalog that its own DDL builds up, running no queries.
/// Statements the engine does not support are counted, not reported.
pub fn check(sql: &str) -> (usize, usize, Vec<Error>) {
    let mut e = Engine { check_only: true, ..Engine::default() };
    let (mut ok, mut skipped, mut errs, mut p) = (0, 0, vec![], 0);
    loop {
        p = crate::lex::skip(sql, p, &Default::default()).0;
        if p >= sql.len() { return (ok, skipped, errs) }
        let (end, r) = e.step(sql, p);
        match r { Ok(_) => ok += 1, Err(e) if e.is_unsupported() => skipped += 1, Err(e) => errs.push(e) }
        p = end;
    }
}

/// Formats a result the way psql does.
pub fn format_table(cols: &[(String, Type)], rows: &[Row]) -> String {
    let cells: Vec<Vec<String>> = rows.iter().map(|r| r.iter().zip(cols).map(|(v, c)| v.show(c.1).replace('\n', "\\n")).collect()).collect();
    let len = |s: &str| s.chars().count();
    let w: Vec<usize> = cols.iter().enumerate().map(|(i, c)| cells.iter().map(|r| len(&r[i])).max().unwrap_or(0).max(len(&c.0))).collect();
    let mut o = String::new();
    let mut line = |v: Vec<String>| { o += v.join("|").trim_end(); o.push('\n') };
    line(cols.iter().zip(&w).map(|(c, w)| format!(" {:^w$} ", c.0)).collect());
    line(w.iter().map(|w| "-".repeat(w + 2)).collect::<Vec<_>>().join("+").split('|').map(String::from).collect());
    for r in &cells { line(r.iter().zip(cols).zip(&w).map(|((x, c), w)| if c.1.is_num() { format!(" {x:>w$} ") } else { format!(" {x:<w$} ") }).collect()) }
    o + &format!("({} row{})\n", rows.len(), if rows.len() == 1 { "" } else { "s" })
}
