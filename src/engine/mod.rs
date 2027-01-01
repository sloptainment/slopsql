//! A SQL engine that works in memory and can keep its database in a file (see `store`).
//!
//! Every statement is parsed with the slopsql dialect grammar, lowered to `ast`, bound and typed
//! against the catalog, and run. A failed statement changes nothing.
pub mod ast;
mod bind;
mod exec;
mod func;
mod lower;
mod store;
pub mod value;

use ast::*;
use bind::*;
use exec::{Ctx, Env, Row};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use store::{Op, Store};
use value::*;
pub use value::{Error, Type, Value};

#[derive(Clone, Debug)]
pub struct TableCol { pub name: String, pub ty: Type, default: Option<B>, not_null: bool, /** GENERATED ALWAYS? */ identity: Option<bool>, generated: Option<B>, next: i64 }
#[derive(Clone, Debug)]
pub struct Unique { name: String, pub cols: Vec<usize>, pub primary: bool, index: bool, keys: HashSet<Key> }
#[derive(Clone, Debug)]
struct Foreign { name: String, cols: Vec<usize>, table: String, refs: Vec<usize>, delete: Action, update: Action }
#[derive(Clone, Debug, Default)]
pub struct Table { pub cols: Vec<TableCol>, pub rows: Vec<Row>, pub uniques: Vec<Unique>, checks: Vec<(String, B)>, foreign: Vec<Foreign>, /** names of plain indexes, kept so DROP INDEX works */ indexes: Vec<String> }
#[derive(Debug)]
pub struct View { pub cols: Vec<String>, pub query: Query }
#[derive(Clone, Debug, Default)]
pub struct Db { pub tables: BTreeMap<String, Rc<Table>>, pub views: BTreeMap<String, Rc<View>> }

#[derive(Debug)]
pub enum Outcome {
    Rows { cols: Vec<(String, Type)>, rows: Vec<Vec<Value>> },
    /// a command tag such as `INSERT 0 3`
    Done(String),
}

#[derive(Default)]
pub struct Engine {
    db: Db, tx: Option<Db>, saves: Vec<(String, Db, usize)>,
    store: Option<Store>,
    /// what the open transaction has changed, kept only when there is a file to save it to
    log: Vec<Op>,
    /// bytes of an unfinished commit that `open` found and dropped
    pub dropped: u64,
    /// bind and type-check only; DDL still updates the catalog
    pub check_only: bool,
}

impl Table {
    fn col(&self, n: &str) -> Res<usize> { self.cols.iter().position(|c| c.name == n).map_or_else(|| err("42703", format!("column {n} does not exist")), Ok) }
    fn cols(&self, v: &[String]) -> Res<Vec<usize>> { v.iter().map(|n| self.col(n)).collect() }
    fn rebuild(&mut self) -> Res<()> {
        let rows = &self.rows;
        for u in &mut self.uniques {
            u.keys.clear();
            for r in rows { if let Some(k) = key_of(r, &u.cols) { if !u.keys.insert(k) { return duplicate(&u.name) } } }
        }
        Ok(())
    }
}
/// `None` when any column is NULL: such rows never collide and never need a parent.
fn key_of(r: &[Value], cols: &[usize]) -> Option<Key> {
    let k: Vec<Value> = cols.iter().map(|c| r[*c].clone()).collect();
    (!k.iter().any(Value::is_null)).then_some(Key(k))
}
fn duplicate<T>(name: &str) -> Res<T> { err("23505", format!("duplicate key violates unique constraint {name}")) }

fn now() -> i64 { std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_micros() as i64) }

impl Engine {
    pub fn new() -> Self { Self::default() }
    /// Opens a database file, creating it if needed. Every commit is on disk before its result is returned.
    pub fn open(path: impl AsRef<std::path::Path>) -> Res<Self> {
        let (store, db, dropped) = Store::open(path.as_ref())?;
        Ok(Engine { db, store: Some(store), dropped, ..Self::default() })
    }
    pub fn in_transaction(&self) -> bool { self.tx.is_some() }

    /// Runs the statement starting at `p`. Returns the offset just past it and what happened.
    pub fn step(&mut self, sql: &str, p: usize) -> (usize, Res<Outcome>) {
        let tree = match crate::mixed(sql, p) {
            Ok(t) => t,
            Err(e) => {
                // valid in one of the full grammars, just not something the engine runs?
                let known = crate::pg::statement(sql, p).map(|t| t.end).ok().or_else(|| crate::ansi_end(sql, p));
                return match known {
                    Some(end) => (end, unsupported::<Outcome>("this statement").map_err(|e| e.at(p))),
                    None => (crate::next_statement(sql, e.pos.max(p), &Default::default()), Err(Error { code: "42601", message: e.message, pos: Some(e.pos) })),
                };
            }
        };
        if let Some(e) = crate::rules::check(sql, &tree).into_iter().find(|e| !e.ansi_only) { return (tree.end, Err(Error { code: "42601", message: e.message, pos: Some(e.pos) })) }
        if self.store.as_ref().is_some_and(|s| s.broken) { return (tree.end, err("58030", "an earlier change could not be saved; reopen the database")) }
        let r = lower::Lower { sql, t: &tree }.stmt().and_then(|s| self.logged(s, &sql[p..tree.end])).map_err(|e| e.at(p));
        (tree.end, r)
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
                if old.tables.get(n).is_some_and(|o| Rc::ptr_eq(o, t) || (o.nexts() == t.nexts() && o.rows.len() == t.rows.len() && o.rows.iter().zip(&t.rows).all(|(a, b)| Rc::ptr_eq(a, b)))) { continue }
                self.log.push(t.snapshot(n));
            }
        }
        if self.tx.is_none() && !self.log.is_empty() { let log = std::mem::take(&mut self.log); self.store.as_mut().unwrap().commit(&log)? }
        r
    }
    fn note(&mut self, op: impl FnOnce() -> Op) { if self.store.is_some() { self.log.push(op()) } }

    fn run(&mut self, s: Stmt) -> Res<Outcome> {
        let done = |t: &str| Ok(Outcome::Done(t.into()));
        // statements that touch several tables roll back through this; it only copies pointers
        let before = matches!(s, Stmt::Update { .. } | Stmt::Delete { .. } | Stmt::Merge { .. } | Stmt::Alter { .. } | Stmt::Drop { .. } | Stmt::CreateTable { .. } | Stmt::CreateTableAs { .. } | Stmt::CreateIndex { .. } | Stmt::Insert { conflict: Some(Conflict { update: Some(_), .. }), .. }).then(|| self.db.clone());
        let r = match s {
            Stmt::Begin => { if self.tx.is_some() { return err("25001", "a transaction is already in progress") } self.tx = Some(self.db.clone()); return done("BEGIN") }
            Stmt::Commit => { self.tx = None; self.saves.clear(); return done("COMMIT") }
            Stmt::Rollback(None) => { if let Some(d) = self.tx.take() { self.db = d } self.saves.clear(); self.log.clear(); return done("ROLLBACK") }
            Stmt::Rollback(Some(n)) => { let i = self.save(&n)?; self.saves.truncate(i + 1); self.db = self.saves[i].1.clone(); self.log.truncate(self.saves[i].2); return done("ROLLBACK") }
            Stmt::Savepoint(n) => { if self.tx.is_none() { return err("25P01", "SAVEPOINT needs a transaction") } self.saves.push((n, self.db.clone(), self.log.len())); return done("SAVEPOINT") }
            Stmt::Release(n) => { let i = self.save(&n)?; self.saves.truncate(i); return done("RELEASE") }
            Stmt::Query(q) => {
                let plan = Binder::new(&self.db).query(&q)?;
                let rows = if self.check_only { vec![] } else { Ctx::new(&self.db, now()).run(&plan, &Env::root())? };
                return Ok(Outcome::Rows { cols: plan.cols, rows: rows.into_iter().map(|r| r.to_vec()).collect() });
            }
            Stmt::CreateTable { name, cols, constraints, if_not_exists } => self.create_table(name, cols, constraints, if_not_exists).map(|_| Outcome::Done("CREATE TABLE".into())),
            Stmt::CreateTableAs { name, cols, query, data, if_not_exists } => self.create_as(name, cols, query, data, if_not_exists),
            Stmt::CreateView { name, cols, query, replace } => self.create_view(name, cols, query, replace),
            Stmt::CreateIndex { unique, name, table, cols, if_not_exists } => self.create_index(unique, name, table, cols, if_not_exists),
            Stmt::Drop { kind, names, if_exists, cascade } => self.drop_all(kind, names, if_exists, cascade),
            Stmt::Alter { table, action } => self.alter(table, action),
            Stmt::Truncate(t) => self.truncate(&t),
            Stmt::Insert { table, alias, cols, source, conflict, returning, user_value } => self.insert(&table, alias, &cols, source, conflict, &returning, user_value),
            Stmt::Update { table, alias, set, from, filter, returning, with } => self.change(&table, alias, Some(&set), &from, filter.as_ref(), &returning, &with),
            Stmt::Delete { table, alias, using, filter, returning, with } => self.change(&table, alias, None, &using, filter.as_ref(), &returning, &with),
            Stmt::Merge { table, alias, using, on, whens } => self.merge(&table, alias, &using, &on, &whens),
        };
        if let (Err(_), Some(d)) = (&r, before) { self.db = d }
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
                        if t.rows.iter().any(|r| r[*i].is_null()) { return err("23502", format!("column {} contains NULLs", t.cols[*i].name)) }
                        t.cols[*i].not_null = true;
                    }
                }
                t.uniques.push(Unique { name, cols: ix, primary, index: false, keys: HashSet::new() });
                t.rebuild()
            }
            Constraint::Check(e, _) => {
                let mut b = Binder::new(&self.db);
                b.push_scope(b.table_scope(table, None)?);
                let x = b.bool(&e)?;
                if !walk(&x, &mut |_| {}) { return unsupported("a subquery in CHECK") }
                let mut cols = vec![];
                walk(&x, &mut |x| if let BK::Ref(0, Src::Row, i) = x.k { if !cols.contains(&i) { cols.push(i) } });
                let name = pick(match cols[..] { [i] => format!("{short}_{}_CHECK", t.cols[i].name), _ => format!("{short}_CHECK") })?;
                let cx = Ctx::new(&self.db, now());
                for r in &t.rows { if cx.eval(&x, &Env::of(r, None))?.truth() == Some(false) { return err("23514", format!("check constraint {name} is violated by an existing row")) } }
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
        let rows = if data && !self.check_only { Ctx::new(&self.db, now()).run(&plan, &Env::root())? } else { vec![] };
        let n = rows.len();
        let cols: Vec<TableCol> = plan.cols.iter().enumerate().map(|(i, c)| TableCol { name: names.get(i).unwrap_or(&c.0).clone(), ty: c.1, default: None, not_null: false, identity: None, generated: None, next: 1 }).collect();
        for (i, c) in cols.iter().enumerate() { if cols[..i].iter().any(|d| d.name == c.name) { return err("42701", format!("column {} appears twice", c.name)) } }
        self.db.tables.insert(name, Rc::new(Table { cols, rows, ..Table::default() }));
        Ok(Outcome::Done(format!("SELECT {n}")))
    }
    fn create_view(&mut self, name: String, cols: Vec<String>, query: Query, replace: bool) -> Res<Outcome> {
        if !(replace && self.db.views.contains_key(&name)) { self.free(&name)? }
        let old = self.db.views.remove(&name);
        let r = Binder::new(&self.db).query(&query).and_then(|p| if cols.len() > p.cols.len() { err("42601", "more column names than columns") } else { Ok(()) });
        if let Err(e) = r { if let Some(o) = old { self.db.views.insert(name, o); } return Err(e) }
        self.db.views.insert(name, Rc::new(View { cols, query }));
        Ok(Outcome::Done("CREATE VIEW".into()))
    }
    fn create_index(&mut self, unique: bool, name: String, table: String, cols: Option<Vec<String>>, quiet: bool) -> Res<Outcome> {
        let t = self.table(&table)?.clone();
        let ix = cols.as_ref().map(|c| t.cols(c)).transpose()?;
        let name = if name.is_empty() { format!("{table}_{}_IDX", cols.map_or("EXPR".into(), |c| c.join("_"))) } else { name };
        let used = self.db.tables.values().any(|t| t.indexes.contains(&name) || t.uniques.iter().any(|u| u.name == name));
        if used { return if quiet { Ok(Outcome::Done("CREATE INDEX".into())) } else { err("42P07", format!("index {name} already exists")) } }
        let t = Rc::make_mut(self.db.tables.get_mut(&table).unwrap());
        if unique { t.uniques.push(Unique { name, cols: ix.unwrap(), primary: false, index: true, keys: HashSet::new() }); t.rebuild()? } else { t.indexes.push(name) }
        Ok(Outcome::Done("CREATE INDEX".into()))
    }
    fn dependents(&self, n: &str) -> Vec<String> { self.db.views.iter().filter(|(_, v)| mentions(&v.query, n)).map(|v| v.0.clone()).collect() }
    fn drop_all(&mut self, kind: &str, names: Vec<String>, quiet: bool, cascade: bool) -> Res<Outcome> {
        for n in &names {
            let known = match kind { "table" => self.db.tables.contains_key(n), "view" => self.db.views.contains_key(n), _ => self.db.tables.values().any(|t| t.indexes.contains(n) || t.uniques.iter().any(|u| u.index && u.name == *n)) };
            if !known { if quiet { continue } return err("42P01", format!("{kind} {n} does not exist")) }
            if kind == "index" {
                for t in self.db.tables.values_mut() { let t = Rc::make_mut(t); t.indexes.retain(|i| i != n); t.uniques.retain(|u| !(u.index && u.name == *n)) }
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
                let cx = Ctx::new(&self.db, now());
                for (i, r) in t.rows.iter().enumerate() {
                    let v = if c.identity.is_some() { Value::Int(i as i64 + 1) } else if let Some(g) = &gen { cx.eval(g, &Env::of(&[r, &[Value::Null][..]].concat(), None))? } else { default.as_ref().map_or(Ok(Value::Null), |d| cx.eval(d, &Env::root()))? };
                    if c.not_null && v.is_null() { return err("23502", format!("column {} contains NULLs", c.name)) }
                    rows.push(r.iter().cloned().chain([v]).collect());
                }
                drop(cx);
                let m = Rc::make_mut(self.db.tables.get_mut(&name).unwrap());
                let last = m.cols.last_mut().unwrap();
                last.generated = gen;
                last.next = t.rows.len() as i64 + 1;
                m.rows = rows;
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
                for u in &mut m.uniques { u.cols.iter_mut().for_each(|k| *k = mv(*k)) }
                for f in &mut m.foreign { f.cols.iter_mut().for_each(|k| *k = mv(*k)) }
                for k in &mut m.checks { remap(&mut k.1, &mv) }
                for g in &mut m.cols { if let Some(g) = &mut g.generated { remap(g, &mv) } }
                for r in &mut m.rows { let mut v = r.to_vec(); v.remove(i); *r = v.into() }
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
                if on && t.rows.iter().any(|r| r[i].is_null()) { return err("23502", format!("column {c} contains NULLs")) }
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
                for r in &mut m.rows { let mut v = r.to_vec(); v[i] = cast(v[i].clone(), from, ty, Cast::Assignment)?; *r = v.into() }
                m.rebuild()?;
            }
        }
        Ok(Outcome::Done("ALTER TABLE".into()))
    }
    fn truncate(&mut self, n: &str) -> Res<Outcome> {
        self.table(n)?;
        if let Some((k, _)) = self.db.tables.iter().find(|(k, t)| *k != n && t.foreign.iter().any(|f| f.table == n)) { return err("0A000", format!("cannot truncate {n}: {k} references it")) }
        let t = Rc::make_mut(self.db.tables.get_mut(n).unwrap());
        t.rows.clear();
        t.rebuild()?;
        Ok(Outcome::Done("TRUNCATE TABLE".into()))
    }

    // ---- data ----

    /// Every non-null foreign key of these rows (or all rows) must have a parent.
    fn check_parents(&self, table: &str, rows: Option<&[Row]>) -> Res<()> {
        let t = &self.db.tables[table];
        for f in &t.foreign {
            let p = &self.db.tables[&f.table];
            let types: Vec<(Type, Type)> = f.cols.iter().zip(&f.refs).map(|(a, b)| (t.cols[*a].ty, p.cols[*b].ty)).collect();
            let known: HashSet<Key> = p.uniques.iter().find(|u| u.cols == f.refs).map_or_else(|| p.rows.iter().filter_map(|r| key_of(r, &f.refs)).collect(), |_| HashSet::new());
            let fast = p.uniques.iter().find(|u| u.cols == f.refs).map_or(&known, |u| &u.keys);
            for r in rows.unwrap_or(&t.rows) {
                let Some(k) = key_of(r, &f.cols) else { continue };
                let k = Key(k.0.into_iter().zip(&types).map(|(v, (a, b))| if a == b { Ok(v) } else { cast(v, *a, *b, Cast::Explicit) }).collect::<Res<_>>()?);
                if !fast.contains(&k) { return err("23503", format!("foreign key {} violated: no matching row in {}", f.name, f.table)) }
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
    fn insert(&mut self, name: &str, alias: Option<String>, cols: &[String], source: Source, conflict: Option<Conflict>, returning: &[Item], user_value: bool) -> Res<Outcome> {
        let t = self.table(name)?.clone();
        let ix: Vec<usize> = if cols.is_empty() { (0..t.cols.len()).collect() } else { t.cols(cols)? };
        // what each row supplies: None means the column's default
        let mut given: Vec<Vec<Option<Value>>> = vec![];
        let mut width = ix.len();
        let cx = Ctx::new(&self.db, now());
        let count = |n: usize| -> Res<()> { if n > ix.len() || (n < ix.len() && !cols.is_empty()) { return err("42601", format!("INSERT has {} target columns but {n} values", ix.len())) } Ok(()) };
        let guard = |i: usize| -> Res<()> {
            if t.cols[i].generated.is_some() || (t.cols[i].identity == Some(true) && !user_value) { return err("428C9", format!("column {} is generated and only accepts DEFAULT", t.cols[i].name)) }
            Ok(())
        };
        match &source {
            Source::Defaults => given.push(vec![]),
            Source::Query(Query { body: Body::Values(rows), with, order, limit: None, offset: None, .. }) if with.is_empty() && order.is_empty() => {
                let mut b = Binder::new(&self.db);
                for r in rows {
                    count(r.len())?;
                    let v = r.iter().zip(&ix).map(|(e, i)| {
                        if matches!(e.kind, ExprKind::Default) { return Ok(None) }
                        guard(*i).map_err(|x| x.at(e.pos))?;
                        let c = &t.cols[*i];
                        let x = b.expr(e)?;
                        let x = coerce(x, c.ty, Cast::Assignment).map_err(|x| Error { message: if x.code == "42804" { format!("column {}: {}", c.name, x.message) } else { x.message }, ..x }.at(e.pos))?;
                        if self.check_only { Ok(Some(Value::Null)) } else { cx.eval(&x, &Env::root()).map(Some) }
                    }).collect::<Res<Vec<_>>>()?;
                    given.push(v);
                }
            }
            Source::Query(q) => {
                let p = Binder::new(&self.db).query(q)?;
                count(p.cols.len())?;
                width = p.cols.len();
                for i in &ix[..width] { guard(*i)? }
                let types: Vec<Type> = ix[..width].iter().map(|i| t.cols[*i].ty).collect();
                let p = recast_how(p, &types, Cast::Assignment)?;
                if !self.check_only { given = cx.run(&p, &Env::root())?.into_iter().map(|r| r.iter().cloned().map(Some).collect()).collect() }
            }
        }
        // ON CONFLICT
        let target = conflict.as_ref().map(|c| -> Res<Vec<usize>> {
            if c.cols.is_empty() { return if c.update.is_some() { err("42601", "ON CONFLICT DO UPDATE needs a conflict target") } else { Ok((0..t.uniques.len()).collect()) } }
            let mut want = t.cols(&c.cols)?;
            want.sort();
            t.uniques.iter().position(|u| { let mut v = u.cols.clone(); v.sort(); v == want }).map_or_else(|| err("42P10", "there is no unique constraint matching the ON CONFLICT columns"), |i| Ok(vec![i]))
        }).transpose()?;
        let scope = Binder::new(&self.db).table_scope(name, alias.as_deref())?;
        let update = match conflict.and_then(|c| c.update) {
            Some((set, filter)) => {
                let mut b = Binder::new(&self.db);
                let mut s = scope.clone();
                let ex = b.table_scope(name, Some("EXCLUDED"))?;
                let n = s.cols.len();
                s.cols.extend(ex.cols);
                s.star.extend(n..2 * n);
                // unqualified names mean the existing row
                for c in &mut s.cols[n..] { c.merged = true }
                b.push_scope(s);
                Some((self.assignments(&mut b, &t, &set)?, filter.map(|f| b.bool(&f)).transpose()?))
            }
            None => None,
        };
        let ret = self.returning(returning, scope)?;
        if self.check_only { return Ok(ret.map_or(Outcome::Done("INSERT 0 0".into()), |r| Outcome::Rows { cols: r.0, rows: vec![] })) }
        let mut next: Vec<i64> = t.cols.iter().map(|c| c.next).collect();
        let mut fresh: Vec<Row> = vec![];
        for g in given {
            let mut r: Vec<Value> = vec![Value::Null; t.cols.len()];
            let mut set = vec![false; t.cols.len()];
            for (i, v) in ix[..width].iter().zip(g) { if let Some(v) = v { r[*i] = v; set[*i] = true } }
            for (i, c) in t.cols.iter().enumerate() {
                if set[i] || c.generated.is_some() { continue }
                if c.identity.is_some() { r[i] = check_int(Some(next[i]), c.ty)?; next[i] += 1 } else if let Some(d) = &c.default { r[i] = cx.eval(d, &Env::root())? }
            }
            Self::generate(&cx, &t, &mut r)?;
            Self::check_row(&cx, &t, &r)?;
            fresh.push(r.into());
        }
        drop(cx);
        let start = t.rows.len();
        drop(t);
        // from here on the table is changed in place; undo by hand if a later row fails
        let mut changed: Vec<Row> = vec![];
        let mut touched: HashSet<usize> = HashSet::new();
        let mut added: Vec<(usize, Key)> = vec![];
        let mut updated = false;
        let r = (|| -> Res<()> {
            for r in fresh {
                let m = Rc::make_mut(self.db.tables.get_mut(name).unwrap());
                let hit = m.uniques.iter().enumerate().find_map(|(i, u)| key_of(&r, &u.cols).filter(|k| u.keys.contains(k)).map(|k| (i, k)));
                let clash = target.as_ref().and_then(|t| t.iter().find_map(|i| key_of(&r, &m.uniques[*i].cols).filter(|k| m.uniques[*i].keys.contains(k)).map(|k| (*i, k))));
                match (clash, hit) {
                    (Some((u, k)), _) => {
                        let Some((set, filter)) = &update else { continue };
                        let at = m.rows.iter().position(|x| key_of(x, &m.uniques[u].cols).as_ref() == Some(&k)).unwrap();
                        if !touched.insert(at) || at >= start { return err("21000", "ON CONFLICT DO UPDATE cannot change the same row twice") }
                        let old = m.rows[at].clone();
                        let both: Vec<Value> = old.iter().chain(r.iter()).cloned().collect();
                        let cx = Ctx::new(&self.db, now());
                        let e = Env::of(&both, None);
                        if let Some(f) = filter { if cx.eval(f, &e)?.truth() != Some(true) { continue } }
                        let t = &self.db.tables[name];
                        let mut new = old.to_vec();
                        for (i, b) in set { new[*i] = cx.eval(b, &e)? }
                        Self::generate(&cx, t, &mut new)?;
                        Self::check_row(&cx, t, &new)?;
                        drop(cx);
                        let new: Row = new.into();
                        updated = true;
                        self.replace(name, vec![(at, Some(new.clone()))])?;
                        changed.push(new);
                    }
                    (None, Some((u, _))) => return duplicate(&m.uniques[u].name),
                    (None, None) => {
                        for (i, u) in m.uniques.iter_mut().enumerate() { if let Some(k) = key_of(&r, &u.cols) { u.keys.insert(k.clone()); added.push((i, k)) } }
                        m.rows.push(r.clone());
                        self.note(|| Op::Push(name.into(), r.clone()));
                        changed.push(r);
                    }
                }
            }
            self.check_parents(name, Some(&changed))
        })();
        if let Err(e) = r {
            if !updated {
                let m = Rc::make_mut(self.db.tables.get_mut(name).unwrap());
                m.rows.truncate(start);
                for (i, k) in added { m.uniques[i].keys.remove(&k); }
            }
            return Err(e);
        }
        if self.db.tables[name].nexts() != next { self.note(|| Op::Next(name.into(), next.clone())) }
        for (c, n) in Rc::make_mut(self.db.tables.get_mut(name).unwrap()).cols.iter_mut().zip(next) { c.next = n }
        let n = changed.len();
        self.finish(ret, changed, format!("INSERT 0 {n}"))
    }

    fn returning(&self, items: &[Item], scope: Scope) -> Res<Option<(Vec<(String, Type)>, Plan)>> {
        if items.is_empty() { return Ok(None) }
        // RETURNING is a select list over the changed rows
        let mut b = Binder::new(&self.db);
        let n = scope.cols.len();
        let p = b.returning(items, scope)?;
        debug_assert!(n > 0);
        Ok(Some((p.cols.clone(), p)))
    }
    fn finish(&self, ret: Option<(Vec<(String, Type)>, Plan)>, rows: Vec<Row>, tag: String) -> Res<Outcome> {
        let Some((cols, plan)) = ret else { return Ok(Outcome::Done(tag)) };
        let Node::Select(s) = &plan.body else { unreachable!() };
        let cx = Ctx::new(&self.db, now());
        let rows = rows.iter().map(|r| s.proj.iter().map(|b| cx.eval(b, &Env::of(r, None))).collect::<Res<Vec<_>>>()).collect::<Res<_>>()?;
        Ok(Outcome::Rows { cols, rows })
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
                out.push((*c, coerce(x, col.ty, Cast::Assignment).map_err(|x| Error { message: format!("column {}: {}", col.name, x.message), ..x }.at(v.pos))?));
            }
        }
        for (i, a) in out.iter().enumerate() { if out[..i].iter().any(|x| x.0 == a.0) { return err("42601", format!("column {} is set twice", t.cols[a.0].name)) } }
        Ok(out)
    }

    #[allow(clippy::too_many_arguments)]
    fn change(&mut self, name: &str, alias: Option<String>, set: Option<&[Assign]>, from: &[From], filter: Option<&Expr>, returning: &[Item], with: &[Cte]) -> Res<Outcome> {
        let t = self.table(name)?.clone();
        let mut b = Binder::new(&self.db);
        let ctes = b.with(with, true)?;
        // target columns, then the target's row number, then FROM / USING
        let (plan, scope) = b.target(name, alias.as_deref(), from)?;
        b.push_scope(scope.clone());
        let filter = filter.map(|f| b.bool(f)).transpose()?;
        let set = set.map(|s| self.assignments(&mut b, &t, s)).transpose()?;
        let (plan, filter) = with_filter(plan, filter);
        let ret = self.returning(returning, scope)?;
        if self.check_only { return Ok(ret.map_or(Outcome::Done("CHECKED".into()), |r| Outcome::Rows { cols: r.0, rows: vec![] })) }
        let cx = Ctx::new(&self.db, now());
        cx.ctes(&ctes, &Env::root())?;
        let n = t.cols.len();
        let mut seen = HashSet::new();
        let (mut edits, mut shown) = (vec![], vec![]);
        for r in cx.from(&plan, &Env::root())? {
            let e = Env::of(&r, None);
            if let Some(f) = &filter { if cx.eval(f, &e)?.truth() != Some(true) { continue } }
            let at = r[n].int() as usize;
            if !seen.insert(at) { continue }
            let new = match &set {
                None => None,
                Some(s) => {
                    let mut v = r[..n].to_vec();
                    for (i, b) in s { v[*i] = cx.eval(b, &e)? }
                    Self::generate(&cx, &t, &mut v)?;
                    Self::check_row(&cx, &t, &v)?;
                    Some(Row::from(v))
                }
            };
            if ret.is_some() { shown.push(match &new { Some(v) => v.iter().chain(&r[n..]).cloned().collect(), None => r.clone() }) }
            edits.push((at, new));
        }
        drop(cx);
        let k = edits.len();
        self.replace(name, edits)?;
        self.finish(ret, shown, format!("{} {k}", if set.is_some() { "UPDATE" } else { "DELETE" }))
    }

    /// Replaces or deletes rows by position, then enforces constraints and referential actions.
    fn replace(&mut self, name: &str, edits: Vec<(usize, Option<Row>)>) -> Res<()> {
        if edits.is_empty() { return Ok(()) }
        self.note(|| Op::Edit(name.into(), edits.clone()));
        let m = Rc::make_mut(self.db.tables.get_mut(name).unwrap());
        let mut old: Vec<(Row, Option<Row>)> = vec![];
        let mut gone = HashSet::new();
        for (at, new) in edits {
            match &new { Some(r) => { old.push((std::mem::replace(&mut m.rows[at], r.clone()), new)) } None => { gone.insert(at); old.push((m.rows[at].clone(), None)) } }
        }
        if !gone.is_empty() { let mut i = 0; m.rows.retain(|_| { i += 1; !gone.contains(&(i - 1)) }) }
        m.rebuild()?;
        let news: Vec<Row> = old.iter().filter_map(|o| o.1.clone()).collect();
        // children first: a cascade may be what makes the new state valid
        let kids: Vec<(String, Foreign)> = self.db.tables.iter().flat_map(|(k, t)| t.foreign.iter().filter(|f| f.table == name).map(|f| (k.clone(), f.clone()))).collect();
        for (kid, f) in kids {
            let p = &self.db.tables[name];
            let left: HashSet<Key> = p.rows.iter().filter_map(|r| key_of(r, &f.refs)).collect();
            let mut moved: HashMap<Key, Option<Vec<Value>>> = HashMap::new();
            for (o, n) in &old {
                if let Some(k) = key_of(o, &f.refs) { if !left.contains(&k) { moved.insert(k, n.as_ref().map(|n| f.refs.iter().map(|c| n[*c].clone()).collect())); } }
            }
            if moved.is_empty() { continue }
            let c = self.db.tables[&kid].clone();
            let mut edits = vec![];
            for (i, r) in c.rows.iter().enumerate() {
                let Some(k) = key_of(r, &f.cols) else { continue };
                let k = Key(k.0.into_iter().zip(f.cols.iter().zip(&f.refs)).map(|(v, (a, b))| cast(v, c.cols[*a].ty, self.db.tables[name].cols[*b].ty, Cast::Explicit)).collect::<Res<_>>()?);
                let Some(to) = moved.get(&k) else { continue };
                let act = if to.is_some() { f.update } else { f.delete };
                let mut v = r.to_vec();
                match (act, to) {
                    (Action::NoAction | Action::Restrict, _) => return err("23503", format!("foreign key {} violated: {kid} still references this row of {name}", f.name)),
                    (Action::Cascade, None) => { edits.push((i, None)); continue }
                    (Action::Cascade, Some(n)) => for (c, x) in f.cols.iter().zip(n) { v[*c] = x.clone() },
                    (Action::SetNull, _) => for c in &f.cols { v[*c] = Value::Null },
                    (Action::SetDefault, _) => { let cx = Ctx::new(&self.db, now()); for k in &f.cols { v[*k] = c.cols[*k].default.as_ref().map_or(Ok(Value::Null), |d| cx.eval(d, &Env::root()))? } }
                }
                let cx = Ctx::new(&self.db, now());
                Self::generate(&cx, &c, &mut v)?;
                Self::check_row(&cx, &c, &v)?;
                edits.push((i, Some(v.into())));
            }
            self.replace(&kid, edits)?;
        }
        self.check_parents(name, Some(&news))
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
        let cx = Ctx::new(&self.db, now());
        let n = t.cols.len();
        let (mut edits, mut fresh, mut seen) = (vec![], vec![], HashSet::new());
        for r in cx.from(&plan, &Env::root())? {
            let e = Env::of(&r, None);
            let matched = !r[at].is_null();
            for (m, c, a) in &acts {
                if *m != matched { continue }
                if let Some(c) = c { if cx.eval(c, &e)?.truth() != Some(true) { continue } }
                if matched && !seen.insert(r[at].int()) { return err("21000", "MERGE cannot change the same row twice") }
                match a {
                    Act::Delete => edits.push((r[at].int() as usize, None)),
                    Act::Update(s) => {
                        let mut v = r[at - n..at].to_vec();
                        for (i, b) in s { v[*i] = cx.eval(b, &e)? }
                        Self::generate(&cx, &t, &mut v)?;
                        Self::check_row(&cx, &t, &v)?;
                        edits.push((r[at].int() as usize, Some(Row::from(v))));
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
        let count = edits.len() + fresh.len();
        self.replace(name, edits)?;
        for (ix, v) in fresh {
            let lit = |v: Option<Value>, ty| match v { Some(v) => Expr { pos: 0, kind: ExprKind::Lit(v, ty) }, None => Expr { pos: 0, kind: ExprKind::Default } };
            let row = v.into_iter().zip(&ix).map(|(v, i)| lit(v, t.cols[*i].ty)).collect();
            let cols: Vec<String> = ix.iter().map(|i| t.cols[*i].name.clone()).collect();
            self.insert(name, None, &cols, Source::Query(lower::plain(Body::Values(vec![row]))), None, &[], false)?;
        }
        Ok(Outcome::Done(format!("MERGE {count}")))
    }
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
pub fn format_table(cols: &[(String, Type)], rows: &[Vec<Value>]) -> String {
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
