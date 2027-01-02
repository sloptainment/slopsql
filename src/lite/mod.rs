//! SQLite's dialect on SQLite's files: what a program written for SQLite expects, where the rest
//! of slopsql follows ANSI SQL and PostgreSQL.
pub mod ast;
mod date;
mod ddl;
mod dml;
mod exec;
mod func;
mod json;
pub mod parse;
mod plan;
mod pragma;
mod schema;
pub mod value;

use crate::sqlite::{self, Cell, File};
use ast::*;
use exec::Run;
pub use exec::Row;
use plan::*;
use schema::*;
use std::collections::HashMap;
use std::rc::Rc;

pub type Res<T> = Result<T, Err>;
/// An error with SQLite's extended result code.
#[derive(Clone, Debug, PartialEq)]
pub struct Err { pub code: i32, pub message: String, /** what else it does, from ON CONFLICT or RAISE */ how: Option<Conflict> }
impl std::fmt::Display for Err { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.message) } }
impl std::error::Error for Err {}
#[cold]
fn fail<T>(m: impl Into<String>) -> Res<T> { Err(Err { code: 1, message: m.into(), how: None }) }
impl std::convert::From<sqlite::Error> for Err {
    fn from(e: sqlite::Error) -> Err { Err { code: match &e { sqlite::Error::Busy => 5, sqlite::Error::Corrupt(_) => 11, sqlite::Error::Unsupported(_) => 1, sqlite::Error::Io(_) => 10 }, message: e.to_string(), how: None } }
}

/// Is this CREATE TABLE … WITHOUT ROWID?
pub fn without_rowid(sql: &str) -> bool { matches!(parse::statement(sql, 0), Ok(parse::Parsed { stmt: Some(Stmt::CreateTable(c)), .. }) if c.without) }

struct Db { name: String, file: File, schema: Rc<Schema>, /** the cookie and the file's epoch that `schema` is for */ seen: Option<(u32, u64)> }
/// A change to take back.
enum Undo { Row(usize, u32, i64, Option<Vec<u8>>), /** was it added? */ Key(usize, u32, Vec<Cell>, Rc<[sqlite::Part]>, bool), All(usize, Box<sqlite::Snapshot>) }

/// What a statement did.
#[derive(Debug, Default)]
pub struct Outcome { pub names: Vec<String>, pub rows: Vec<Row>, /** does it return rows, even if none? */ pub is_query: bool }

enum Kind { Select(Sel), Insert(Box<dml::InsertPlan>), Change(Box<dml::ChangePlan>) }
struct Prog { kind: Kind, regs: usize, plans: Vec<Rc<CtePlan>>, names: Vec<String>, writes: Option<usize>, gen: u64 }

/// A connection: a main database, a temporary one, and those attached.
pub struct Conn {
    dbs: Vec<Db>, world: func::World,
    /// inside BEGIN or a SAVEPOINT?
    tx: bool, saves: Vec<(String, usize, usize, bool)>, undo: Vec<Undo>,
    /// foreign keys whose rows may have no parent: those to look at when the statement ends, and when the transaction does
    due: Vec<dml::Due>, later: Vec<dml::Due>,
    pub foreign_keys: bool, recursive: bool, defer: bool, read_only: bool, no_check: bool,
    cache: HashMap<Rc<str>, Rc<Prog>>, /** changes with any schema */ gen: u64,
    programs: HashMap<(usize, u8), Rc<Vec<Prog>>>, depth: usize, /** triggers that are running */ firing: Vec<usize>, settings: HashMap<String, String>,
}

impl Conn {
    pub fn open(path: impl AsRef<std::path::Path>) -> Res<Conn> { Ok(Conn::with(File::open(path)?)) }
    pub fn memory() -> Conn { Conn::with(File::memory()) }
    fn with(main: File) -> Conn {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.as_nanos() as u64);
        let db = |name: &str, file| Db { name: name.into(), file, schema: Rc::default(), seen: None };
        Conn { dbs: vec![db("main", main), db("temp", File::memory())], world: func::World { changes: 0, total: 0, last: 0, now: 0, seed: t | 1, case: false }, tx: false, saves: vec![], undo: vec![], due: vec![], later: vec![], foreign_keys: false, recursive: false, defer: false, read_only: false, no_check: false, cache: HashMap::new(), gen: 0, programs: HashMap::new(), depth: 0, firing: vec![], settings: HashMap::new() }
    }
    pub fn changes(&self) -> i64 { self.world.changes }
    pub fn total_changes(&self) -> i64 { self.world.total }
    pub fn last_insert_rowid(&self) -> i64 { self.world.last }
    pub fn in_transaction(&self) -> bool { self.tx }
    /// How long to wait for other connections.
    pub fn set_patience(&mut self, d: std::time::Duration) { for x in &mut self.dbs { x.file.patience = d } }

    /// Runs a script and returns what its last statement did.
    pub fn execute(&mut self, sql: &str) -> Res<Outcome> {
        let (mut at, mut out) = (0, Outcome::default());
        while let (end, Some(r)) = self.step(sql, at, &[]) { at = end; out = r?; }
        Ok(out)
    }
    /// Runs one statement with values for its parameters.
    pub fn query(&mut self, sql: &str, binds: &[Cell]) -> Res<Outcome> { self.step(sql, 0, binds).1.unwrap_or_else(|| Ok(Outcome::default())) }
    /// Runs the statement at `at`. Returns where it ends, and `None` if there was none left.
    pub fn step(&mut self, sql: &str, at: usize, binds: &[Cell]) -> (usize, Option<Res<Outcome>>) {
        if at == 0 {
            if let Some(p) = self.cache.get(sql).cloned() { return (sql.len(), Some(self.turn(p.writes, |c| { if p.gen != c.gen { c.cache.remove(sql); return c.fresh(sql, sql, 0, binds).1.unwrap_or_else(|| fail("the statement is gone")) } c.run(&p, binds) }))) }
        }
        match parse::statement(sql, at) {
            Err(e) => (sql.len(), Some(fail(e.message))),
            Ok(parse::Parsed { stmt: None, end, .. }) => if end >= sql.len() { (end, None) } else { self.step(sql, end, binds) },
            Ok(p) => { let text = &sql[at..p.end]; let r = self.top(p.stmt.expect("checked"), sql, text, binds); (p.end, Some(r)) }
        }
    }
    fn fresh(&mut self, sql: &str, text: &str, at: usize, binds: &[Cell]) -> (usize, Option<Res<Outcome>>) { match parse::statement(sql, at) { Ok(parse::Parsed { stmt: Some(s), end, .. }) => (end, Some(self.data(&s, sql, text, binds))), Ok(p) => (p.end, None), Err(e) => (sql.len(), Some(fail(e.message))) } }
    fn top(&mut self, s: Stmt, sql: &str, text: &str, binds: &[Cell]) -> Res<Outcome> {
        let done = || Ok(Outcome::default());
        match s {
            Stmt::Begin(k) => {
                if self.tx { return fail("cannot start a transaction within a transaction") }
                if k > 0 { let r = self.dbs[0].file.begin_write(); if let Err(e) = r { self.dbs[0].file.end()?; return Err(e.into()) } }
                self.tx = true;
                done()
            }
            Stmt::Commit => { if !self.tx { return fail("cannot commit - no transaction is active") } self.commit()?; done() }
            Stmt::Rollback(None) => { if !self.tx { return fail("cannot rollback - no transaction is active") } self.abandon()?; done() }
            Stmt::Savepoint(n) => { let began = !self.tx; self.tx = true; self.saves.push((n, self.undo.len(), self.later.len(), began)); done() }
            Stmt::Release(n) => {
                let Some(i) = self.saves.iter().rposition(|s| same(&s.0, &n)) else { return fail(format!("no such savepoint: {n}")) };
                if i == 0 && self.saves[0].3 { self.commit()? } else { self.saves.truncate(i) }
                done()
            }
            Stmt::Rollback(Some(n)) => {
                let Some(i) = self.saves.iter().rposition(|s| same(&s.0, &n)) else { return fail(format!("no such savepoint: {n}")) };
                let (_, undo, later, _) = self.saves[i];
                self.saves.truncate(i + 1);
                self.take_back(undo)?;
                self.later.truncate(later);
                done()
            }
            s @ (Stmt::Select(_) | Stmt::Insert(_) | Stmt::Update(_) | Stmt::Delete(_)) => {
                let w = match &s { Stmt::Select(_) => None, Stmt::Insert(Insert { db, table, .. }) | Stmt::Update(Update { db, table, .. }) | Stmt::Delete(Delete { db, table, .. }) => Some((db.clone(), table.clone())), _ => unreachable!() };
                self.turn(None, |c| {
                    if let Some((db, t)) = w { let d = c.table(db.as_deref(), &t)?.db; c.writing(d)? }
                    c.data(&s, sql, text, binds)
                }).inspect_err(|e| if e.code == 19 && !matches!(e.how, Some(Conflict::Fail)) { self.world.changes = 0 })
            }
            Stmt::Explain(_, s) => self.turn(None, |c| c.explain(&s, sql)),
            Stmt::Pragma(db, n, v) => self.pragma(db, &n, v),
            s => self.turn(None, |c| c.define(s, text)),
        }
    }
    /// Does something with the databases held for reading, and ends the transaction if it was only for this.
    fn turn<T>(&mut self, writes: Option<usize>, f: impl FnOnce(&mut Conn) -> Res<T>) -> Res<T> {
        self.world.now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_millis() as i64);
        let (mark, later) = (self.undo.len(), self.later.len());
        let r = self.refresh().and_then(|_| { if let Some(d) = writes { self.writing(d)? } f(self) }).and_then(|x| self.settle_due().map(|_| x));
        self.due.clear();
        match r {
            Ok(x) => { if !self.tx { self.commit()? } Ok(x) }
            Err(e) => {
                (self.depth, self.firing) = (0, vec![]);
                match e.how {
                    Some(Conflict::Fail) => if !self.tx { self.commit()? },
                    Some(Conflict::Rollback) => self.abandon()?,
                    _ => { self.take_back(mark)?; self.later.truncate(later); if !self.tx { self.abandon()? } }
                }
                Err(e)
            }
        }
    }
    /// Takes read locks, and reads schemas that are new or changed.
    fn refresh(&mut self) -> Res<()> {
        for i in 0..self.dbs.len() {
            let d = &mut self.dbs[i];
            d.file.begin_read()?;
            let now = (d.file.cookie(), d.file.epoch);
            if d.seen != Some(now) {
                // a cached page that went stale says nothing about the schema
                if d.seen.is_none_or(|s| s.0 != now.0) || d.file.in_memory() { self.reload(i)? } else { d.seen = Some(now) }
            }
        }
        Ok(())
    }
    fn reload(&mut self, i: usize) -> Res<()> {
        let d = &mut self.dbs[i];
        let e = d.file.schema()?;
        d.schema = Rc::new(load(&e, i, d.file.old_records())?);
        d.seen = Some((d.file.cookie(), d.file.epoch));
        self.gen += 1;
        self.programs.clear();
        if self.cache.len() > 500 { self.cache.clear() }
        Ok(())
    }
    fn writing(&mut self, db: usize) -> Res<()> { if self.read_only { return Err(Err { code: 8, message: "attempt to write a readonly database".into(), how: None }) } let f = &mut self.dbs[db].file; let before = f.epoch; f.begin_write()?; if f.epoch != before { self.refresh()? } Ok(()) }
    fn commit(&mut self) -> Res<()> {
        // what was put off until now
        let later = std::mem::take(&mut self.later);
        if let Err(e) = self.check_due(&later) { self.later = later; return Err(e) }
        for i in 0..self.dbs.len() { if self.dbs[i].file.in_write() { if let Err(e) = self.dbs[i].file.commit() { if !matches!(e, sqlite::Error::Busy) { self.abandon()? } return Err(e.into()) } } }
        self.over()
    }
    fn abandon(&mut self) -> Res<()> {
        self.later.clear();
        if self.dbs.iter().any(|d| d.file.in_memory()) { self.take_back(0)? }
        for d in &mut self.dbs { if d.file.in_write() && !d.file.in_memory() { let _ = d.file.rollback(); d.seen = None } else if d.file.in_write() { d.file.commit()? } }
        self.over()
    }
    fn over(&mut self) -> Res<()> { self.tx = false; self.defer = false; self.saves.clear(); self.undo.clear(); for d in &mut self.dbs { d.file.end()? } Ok(()) }
    fn take_back(&mut self, left: usize) -> Res<()> {
        let mut schemas = vec![];
        while self.undo.len() > left {
            match self.undo.pop().expect("checked") {
                Undo::Row(d, root, id, old) => { let f = &mut self.dbs[d].file; if !f.in_write() { continue } match old { Some(r) => f.insert(root, id, &r)?, None => { f.delete(root, id)?; } } }
                Undo::Key(d, root, k, parts, added) => { let f = &mut self.dbs[d].file; if !f.in_write() { continue } if added { f.delete_key(root, &k, &parts)?; } else { f.insert_key(root, &k, &parts)?; } }
                Undo::All(d, s) => { self.dbs[d].file.restore(*s); schemas.push(d) }
            }
        }
        for d in schemas { self.reload(d)? }
        Ok(())
    }

    // ---- data ----

    fn compile(&mut self, s: &Stmt, sql: &str, frame: Option<&Scope>, first: usize, pure: bool, home: Option<usize>) -> Res<Prog> {
        let gen = self.gen;
        let mut p = Planner::new(self, sql.into());
        p.regs = first;
        (p.pure, p.home) = (pure, home);
        let (kind, names, writes) = match s {
            Stmt::Select(q) => { let s = p.select(q, frame)?; let n = s.names.clone(); (Kind::Select(s), n, None) }
            Stmt::Insert(i) => { let x = p.insert(i, frame)?; let n = x.ret_names(); let w = x.db(); (Kind::Insert(Box::new(x)), n, Some(w)) }
            Stmt::Update(u) => { let x = p.update(u, frame)?; let n = x.ret_names(); let w = x.db(); (Kind::Change(Box::new(x)), n, Some(w)) }
            Stmt::Delete(d) => { let x = p.delete(d, frame)?; let n = x.ret_names(); let w = x.db(); (Kind::Change(Box::new(x)), n, Some(w)) }
            _ => return fail("not a statement about rows"),
        };
        Ok(Prog { kind, regs: p.regs, plans: std::mem::take(&mut p.cte_log), names, writes, gen })
    }
    fn data(&mut self, s: &Stmt, sql: &str, text: &str, binds: &[Cell]) -> Res<Outcome> {
        let p = Rc::new(self.compile(s, sql, None, 0, false, None)?);
        if text.len() == sql.len() && sql.len() < 10_000 { self.cache.insert(sql.into(), p.clone()); }
        self.run(&p, binds)
    }
    fn run(&mut self, p: &Prog, binds: &[Cell]) -> Res<Outcome> {
        let mut o = Outcome { names: p.names.clone(), rows: vec![], is_query: !p.names.is_empty() };
        let n = self.start(p, vec![], binds.into(), &mut |_, r| { o.rows.push(r.into()); Ok(true) }).inspect_err(|e| if !matches!(p.kind, Kind::Select(_)) && !matches!(e.how, Some(Conflict::Fail)) { self.world.changes = 0 })?;
        if !matches!(p.kind, Kind::Select(_)) { self.world.changes = n; }
        Ok(o)
    }
    /// Runs a program whose first registers are given, and returns how many rows it changed.
    fn start(&mut self, p: &Prog, frame: Vec<Cell>, binds: Rc<[Cell]>, sink: exec::Sink) -> Res<i64> {
        let mut run = Run::new(self, p.regs, binds, p.plans.clone());
        run.changing = !matches!(p.kind, Kind::Select(_));
        for (r, v) in run.regs.iter_mut().zip(frame) { *r = v }
        match &p.kind { Kind::Select(s) => { run.select(s, sink)?; Ok(0) } Kind::Insert(i) => run.insert(i, sink), Kind::Change(c) => run.change(c, sink) }
    }
    /// A query of slopsql's own, such as looking for the parent of a row.
    fn inner(&mut self, sql: &str, db: usize, binds: &[Cell]) -> Res<Vec<Row>> {
        let key: Rc<str> = format!("{db}\0{sql}").into();
        let p = match self.cache.get(&key).filter(|p| p.gen == self.gen) { Some(p) => p.clone(), None => {
            let parse::Parsed { stmt: Some(s), .. } = parse::statement(sql, 0).map_err(|e| Err { code: 1, message: e.message, how: None })? else { return fail("nothing to run") };
            let p = Rc::new(self.compile(&s, sql, None, 0, false, Some(db))?);
            self.cache.insert(key, p.clone());
            p
        } };
        let mut rows = vec![];
        self.start(&p, vec![], binds.into(), &mut |_, r| { rows.push(r.into()); Ok(true) })?;
        Ok(rows)
    }

    // ---- names ----

    fn db(&self, n: &str) -> Res<usize> { self.dbs.iter().position(|d| same(&d.name, n)).map_or_else(|| fail(format!("unknown database {n}")), Ok) }
    fn table(&self, db: Option<&str>, name: &str) -> Res<Rc<Table>> {
        let low = name.to_lowercase();
        let all: Vec<usize> = match db { Some(d) => match self.dbs.iter().position(|x| same(&x.name, d)) { Some(i) => vec![i], None => return fail(format!("no such table: {d}.{name}")) }, None => [1, 0].into_iter().chain(2..self.dbs.len()).collect() };
        if matches!(&low[..], "sqlite_master" | "sqlite_schema" | "sqlite_temp_master" | "sqlite_temp_schema") {
            let d = if low.contains("temp") { 1 } else { db.map_or(0, |_| all[0]) };
            let col = |n: &str, ty: &str| Col { name: n.into(), ty: ty.into(), aff: value::Aff::of(ty), coll: sqlite::Collation::Binary, not_null: None, default: None, gen: None, pk: 0 };
            return Ok(Rc::new(Table { name: low, db: d, root: 1, cols: vec![col("type", "TEXT"), col("name", "TEXT"), col("tbl_name", "TEXT"), col("rootpage", "INT"), col("sql", "TEXT")], alias: None, auto: false, pk_conflict: Conflict::Abort, clustered: None, strict: false, stored: (0..5).collect(), indexes: vec![], checks: vec![], fks: vec![], view: None, triggers: vec![], sql: String::new() }));
        }
        for i in all { if let Some(t) = self.dbs[i].schema.tables.get(&low) { return Ok(t.clone()) } }
        fail(format!("no such table: {}{name}", db.map_or(String::new(), |d| format!("{d}."))))
    }
    fn estimate(&mut self, t: &Table) -> f64 { self.dbs[t.db].file.about(t.root).map_or(1000.0, |n| n as f64) }
}
