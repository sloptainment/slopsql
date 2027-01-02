//! SQLite's dialect on SQLite's files: what a program written for SQLite expects, where the rest
//! of slopsql follows ANSI SQL and PostgreSQL.
pub mod ast;
mod bulk;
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
mod shape;
pub mod value;

use crate::stack;
use crate::sqlite::{self, Cell, File};
use ast::*;
use exec::Run;
pub use exec::Row;
use plan::*;
use schema::*;
use std::collections::HashMap;
use std::rc::Rc;

pub type Res<T> = Result<T, Err>;
/// An error.
#[derive(Clone, Debug, PartialEq)]
pub struct Err { of: Box<Fault> }
impl std::convert::From<Fault> for Err { #[cold] fn from(f: Fault) -> Err { Err { of: Box::new(f) } } }
impl std::ops::Deref for Err { type Target = Fault; fn deref(&self) -> &Fault { &self.of } }
/// What is wrong, with SQLite's extended result code.
#[derive(Clone, Debug, PartialEq)]
pub struct Fault { pub code: i32, pub message: String, /** what else it does, from ON CONFLICT or RAISE */ how: Option<Conflict> }
impl std::fmt::Display for Err { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.message) } }
impl std::error::Error for Err {}
#[cold]
fn fail<T>(m: impl Into<String>) -> Res<T> { let message = m.into(); Err(Fault { code: if message == "string or blob too big" { 18 } else { 1 }, message, how: None }.into()) }
impl std::convert::From<sqlite::Error> for Err {
    fn from(e: sqlite::Error) -> Err { Fault { code: match &e { sqlite::Error::Busy => 5, sqlite::Error::Corrupt(_) => 11, sqlite::Error::Stranger => 26, sqlite::Error::Unsupported(_) => 1, sqlite::Error::Io(_) => 10 }, message: e.to_string(), how: None }.into() }
}

/// Is this CREATE TABLE … WITHOUT ROWID?
pub fn without_rowid(sql: &str) -> bool { matches!(parse::statement(sql, 0), Ok(parse::Parsed { stmt: Some(Stmt::CreateTable(c)), .. }) if c.without) }

struct Db { name: String, file: File, schema: Rc<Schema>, /** the cookie and the file's epoch that `schema` is for */ seen: Option<(u32, u64)> }
/// What a statement did.
#[derive(Debug, Default)]
pub struct Outcome { pub names: Rc<[String]>, pub rows: Vec<Row>, /** does it return rows, even if none? */ pub is_query: bool }

/// A statement that is ready to run.
pub struct Statement { sql: Rc<str>, prog: Option<Rc<Prog>> }

enum Kind { Select(Sel), Insert(Box<dml::InsertPlan>), Change(Box<dml::ChangePlan>) }
struct Prog { /** does it take a large stack? */ steep: bool, /** does it look at the schema table? */ schema: bool, /** could it fail halfway, with something written? */ careful: bool, kind: Kind, regs: usize, plans: Vec<Rc<CtePlan>>, names: Rc<[String]>, writes: Option<usize>, gen: u64, /** for queries that only look rows up */ takes: Option<Box<[exec::Take]>> }

/// A savepoint: its name, how many marks each database had if it was being written, how much was put off, and whether it began the transaction.
struct Save { name: String, marks: Vec<Option<usize>>, later: usize, began: bool }

/// A connection: a main database, a temporary one, and those attached.
pub struct Conn {
    dbs: Vec<Db>, world: func::World,
    /// inside BEGIN or a SAVEPOINT?
    tx: bool, saves: Vec<Save>,
    /// may the statement fail with something written; the databases that got a mark to go back to if so; and was anything written without one?
    careful: bool, marked: Vec<usize>, loose: bool,
    /// foreign keys whose rows may have no parent: those to look at when the statement ends, and when the transaction does
    due: Vec<dml::Due>, later: Vec<dml::Due>,
    pub foreign_keys: bool, recursive: bool, defer: bool, read_only: bool, no_check: bool,
    /// set by others to stop what is running
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>, ticks: u32,
    /// is there something in a schema that takes a large stack?
    steep: bool,
    cache: HashMap<Rc<str>, Rc<Prog>>, /** changes with any schema */ gen: u64,
    programs: HashMap<(usize, u8, u8), Rc<Vec<Prog>>>, /** triggers that are being compiled */ making: Vec<(usize, u8, u8)>, depth: usize, /** triggers that are running */ firing: Vec<usize>, scraps: Option<exec::Scraps>, shapes: shape::Shapes, /** is there an index on some rows only? then plans depend on values */ partial: bool, settings: HashMap<String, String>,
}

impl Conn {
    pub fn open(path: impl AsRef<std::path::Path>) -> Res<Conn> { Ok(Conn::with(File::open(path)?)) }
    pub fn memory() -> Conn { Conn::with(File::memory()) }
    fn with(main: File) -> Conn {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |d| d.as_nanos() as u64);
        let db = |name: &str, file| Db { name: name.into(), file, schema: Rc::default(), seen: None };
        Conn { dbs: vec![db("main", main), db("temp", File::memory())], world: func::World { changes: 0, total: 0, last: 0, now: 0, seed: t | 1, case: false }, tx: false, saves: vec![], careful: true, marked: vec![], loose: false, due: vec![], later: vec![], foreign_keys: false, recursive: false, defer: false, read_only: false, no_check: false, steep: false, stop: Default::default(), ticks: 0, cache: HashMap::new(), gen: 0, programs: HashMap::new(), making: vec![], depth: 0, firing: vec![], scraps: None, shapes: shape::Shapes::default(), partial: false, settings: HashMap::new() }
    }
    pub fn changes(&self) -> i64 { self.world.changes }
    pub fn total_changes(&self) -> i64 { self.world.total }
    pub fn last_insert_rowid(&self) -> i64 { self.world.last }
    pub fn in_transaction(&self) -> bool { self.tx }
    /// Setting this, from any thread, stops the statement that is running with the error "interrupted".
    pub fn interrupter(&self) -> std::sync::Arc<std::sync::atomic::AtomicBool> { self.stop.clone() }
    #[inline]
    fn tick(&mut self) -> Res<()> { self.ticks = self.ticks.wrapping_add(1); if self.ticks & 255 == 0 { self.stopped() } else { Ok(()) } }
    fn stopped(&mut self) -> Res<()> { if self.stop.swap(false, std::sync::atomic::Ordering::Relaxed) { Err(Fault { code: 9, message: "interrupted".into(), how: None }.into()) } else { Ok(()) } }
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
    /// Gets a statement ready to run many times.
    pub fn prepare(&mut self, sql: &str) -> Res<Statement> {
        if self.steep && !stack::is_big() { return stack::big(|| self.prepare(sql)) }
        let s = parse::statement(sql, 0);
        if matches!(&s, Err(e) if e.is_steep()) { return stack::big(|| self.prepare(sql)) }
        let s = s.map_err(|e| -> Err { Fault { code: 1, message: e.message, how: None }.into() })?;
        let prog = match &s.stmt { Some(s @ (Stmt::Select(_) | Stmt::Insert(_) | Stmt::Update(_) | Stmt::Delete(_))) => Some(Rc::new(self.turn(|c| c.compile(s, sql, None, 0, false, None))?)), _ => None };
        Ok(Statement { sql: sql.into(), prog })
    }
    /// Runs a prepared statement with values for its parameters.
    pub fn run_prepared(&mut self, s: &mut Statement, binds: &[Cell]) -> Res<Outcome> {
        let Some(p) = s.prog.clone() else { return self.query(&s.sql, binds) };
        if (p.steep || self.steep) && !stack::is_big() { return stack::big(|| self.run_prepared(s, binds)) }
        self.turn(|c| {
            if p.gen == c.gen { c.ready(&p)?; if p.gen == c.gen { return c.run(&p, binds) } }
            // the schema is another one now
            let parse::Parsed { stmt: Some(x), .. } = parse::statement(&s.sql, 0).map_err(|e| -> Err { Fault { code: 1, message: e.message, how: None }.into() })? else { return fail("the statement is gone") };
            let p = Rc::new(c.compile(&x, &s.sql, None, 0, false, None)?);
            c.ready(&p)?;
            if p.gen != c.gen { return c.data(&x, &s.sql, &s.sql, binds) }
            s.prog = Some(p.clone());
            c.run(&p, binds)
        })
    }
    /// Runs the statement at `at`. Returns where it ends, and `None` if there was none left.
    pub fn step(&mut self, sql: &str, at: usize, binds: &[Cell]) -> (usize, Option<Res<Outcome>>) {
        if self.steep && !stack::is_big() { return stack::big(|| self.step(sql, at, binds)) }
        if at == 0 {
            if let Some(p) = self.cache.get(sql).cloned() {
                if p.steep && !stack::is_big() { return stack::big(|| self.step(sql, at, binds)) }
                return (sql.len(), Some(self.turn(|c| {
                    if p.gen == c.gen { c.ready(&p)?; if p.gen == c.gen { return c.run(&p, binds) } }
                    c.cache.remove(sql);
                    c.fresh(sql, sql, 0, binds).1.unwrap_or_else(|| fail("the statement is gone"))
                })))
            }
            if binds.is_empty() { if let Some(r) = self.shared(sql) { return (sql.len(), Some(r)) } }
        }
        match parse::statement(sql, at) {
            Err(e) if e.is_steep() => stack::big(|| self.step(sql, at, binds)),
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
            Stmt::Savepoint(n) => { let began = !self.tx; self.tx = true; let marks = self.dbs.iter_mut().map(|d| d.file.in_write().then(|| { d.file.mark(); d.file.marks() - 1 })).collect(); self.saves.push(Save { name: n, marks, later: self.later.len(), began }); done() }
            Stmt::Release(n) => {
                let Some(i) = self.saves.iter().rposition(|s| same(&s.name, &n)) else { return fail(format!("no such savepoint: {n}")) };
                if i == 0 && self.saves[0].began { self.commit()? } else {
                    for (d, m) in self.saves[i].marks.iter().enumerate() { if let (Some(m), Some(d)) = (m, self.dbs.get_mut(d)) { while d.file.marks() > *m { d.file.unmark() } } }
                    self.saves.truncate(i)
                }
                done()
            }
            Stmt::Rollback(Some(n)) => {
                let Some(i) = self.saves.iter().rposition(|s| same(&s.name, &n)) else { return fail(format!("no such savepoint: {n}")) };
                self.saves.truncate(i + 1);
                let (marks, later) = (self.saves[i].marks.clone(), self.saves[i].later);
                for (d, x) in self.dbs.iter_mut().enumerate() {
                    match marks.get(d).copied().flatten() { Some(m) => { while x.file.marks() > m { x.file.back() } x.file.mark() } None => if x.file.in_write() { x.file.rollback()? } }
                }
                self.later.truncate(later);
                done()
            }
            s @ (Stmt::Select(_) | Stmt::Insert(_) | Stmt::Update(_) | Stmt::Delete(_)) => self.turn(|c| c.data(&s, sql, text, binds)).inspect_err(|e| if e.code == 19 && !matches!(e.how, Some(Conflict::Fail)) { self.world.changes = 0 }),
            Stmt::Explain(_, s) => self.turn(|c| c.explain(&s, sql)),
            Stmt::Pragma(db, n, v) => self.pragma(db, &n, v),
            s => self.turn(|c| c.define(s, text)),
        }
    }
    /// Does something with the databases held for reading, and ends the transaction if it was only for this.
    fn turn<T>(&mut self, f: impl FnOnce(&mut Conn) -> Res<T>) -> Res<T> {
        self.world.now = 0;
        self.careful = true;
        let later = self.later.len();
        let r = self.refresh().and_then(|_| f(self)).and_then(|x| { if !self.due.is_empty() { if let Err(e) = self.settle_due() { self.world.total -= self.world.changes; self.world.changes = 0; return Err(e) } } Ok(x) });
        match r {
            Ok(x) => { for d in std::mem::take(&mut self.marked) { self.dbs[d].file.unmark() } self.loose = false; if !self.tx { self.commit()? } Ok(x) }
            Err(e) => {
                self.due.clear();
                (self.depth, self.firing) = (0, vec![]);
                let marked = std::mem::take(&mut self.marked);
                let loose = std::mem::take(&mut self.loose);
                match e.how {
                    Some(Conflict::Fail) => { for d in marked { self.dbs[d].file.unmark() } if !self.tx { self.commit()? } }
                    Some(Conflict::Rollback) => self.abandon()?,
                    // something broke in the middle of a statement that could not fail there
                    _ if loose => self.abandon()?,
                    _ => { for d in marked { self.dbs[d].file.back() } self.later.truncate(later); if !self.tx { self.abandon()? } }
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
        // once it has something that goes deep, everything gets the room for it
        self.steep |= e.iter().any(|e| e.sql.as_ref().is_some_and(|s| stack::deep(s, 0)));
        let plain = d.file.old_records();
        d.schema = Rc::new(if self.steep { stack::big(|| load(&e, i, plain)) } else { load(&e, i, plain) }?);
        d.seen = Some((d.file.cookie(), d.file.epoch));
        self.gen += 1;
        self.partial = self.dbs.iter().any(|d| d.schema.tables.values().any(|t| t.indexes.iter().any(|i| i.filter.is_some())));
        self.programs.clear();
        if self.cache.len() > 500 { self.cache.clear() }
        Ok(())
    }
    /// Before anything in a database changes.
    fn writing(&mut self, db: usize) -> Res<()> {
        if self.read_only { return Err(Fault { code: 8, message: "attempt to write a readonly database".into(), how: None }.into()) }
        let f = &mut self.dbs[db].file;
        if !f.in_write() {
            let before = f.epoch;
            f.begin_write()?;
            // a database in memory has no file to go back to
            if self.tx && f.in_memory() { f.mark() }
            if f.epoch != before { self.refresh()? }
        }
        let f = &mut self.dbs[db].file;
        if self.careful && (self.tx || f.in_memory()) && !self.marked.contains(&db) { f.mark(); self.marked.push(db) }
        Ok(())
    }
    fn commit(&mut self) -> Res<()> {
        // what was put off until now
        let later = std::mem::take(&mut self.later);
        if let Err(e) = self.check_due(&later) { self.later = later; return Err(e) }
        for i in 0..self.dbs.len() { if self.dbs[i].file.in_write() { if let Err(e) = self.dbs[i].file.commit() { if !matches!(e, sqlite::Error::Busy) { self.abandon()? } return Err(e.into()) } } }
        self.over()
    }
    fn abandon(&mut self) -> Res<()> {
        self.later.clear();
        for d in &mut self.dbs { if d.file.in_write() { let _ = d.file.rollback(); } }
        self.over()
    }
    fn over(&mut self) -> Res<()> { self.tx = false; self.defer = false; self.saves.clear(); for d in &mut self.dbs { d.file.end()? } Ok(()) }

    // ---- data ----

    fn compile(&mut self, s: &Stmt, sql: &str, frame: Option<&Scope>, first: usize, pure: bool, home: Option<usize>) -> Res<Prog> {
        let gen = self.gen;
        let mut p = Planner::new(self, sql.into());
        p.regs = first;
        (p.pure, p.home) = (pure, home);
        p.in_trigger = frame.is_some();
        let (kind, names, writes) = match s {
            Stmt::Select(q) => { let s = p.select(q, frame)?; let n = s.names.clone(); (Kind::Select(s), n, None) }
            Stmt::Insert(i) => { let x = p.insert(i, frame)?; let n = x.ret_names(); let w = x.db(); (Kind::Insert(Box::new(x)), n, Some(w)) }
            Stmt::Update(u) => { let x = p.update(u, frame)?; let n = x.ret_names(); let w = x.db(); (Kind::Change(Box::new(x)), n, Some(w)) }
            Stmt::Delete(d) => { let x = p.delete(d, frame)?; let n = x.ret_names(); let w = x.db(); (Kind::Change(Box::new(x)), n, Some(w)) }
            _ => return fail("not a statement about rows"),
        };
        let careful = match &kind { Kind::Select(_) => false, Kind::Insert(i) => p.c.insert_careful(i), Kind::Change(c) => p.c.change_careful(c) };
        let schema = p.looked_at.iter().any(|t| t.1 == 1);
        let takes = if let Kind::Select(s) = &kind { s.takes() } else { None };
        let (steep, regs, plans) = (stack::is_big() || p.far, p.regs, std::mem::take(&mut p.cte_log));
        self.foresee(&kind)?;
        Ok(Prog { steep, takes, schema, careful, kind, regs, plans, names: names.into(), writes, gen })
    }
    fn data(&mut self, s: &Stmt, sql: &str, text: &str, binds: &[Cell]) -> Res<Outcome> {
        let p = Rc::new(self.compile(s, sql, None, 0, false, None)?);
        if text.len() == sql.len() && sql.len() < 10_000 { if self.cache.len() > 1000 { self.cache.clear() } self.cache.insert(sql.into(), p.clone()); }
        self.ready(&p)?;
        // another connection may have changed the schema just before this one could write
        if p.gen != self.gen { let p = self.compile(s, sql, None, 0, false, None)?; return self.run(&p, binds) }
        self.run(&p, binds)
    }
    fn ready(&mut self, p: &Prog) -> Res<()> { self.careful = p.careful; if let Some(d) = p.writes { self.writing(d)? } Ok(()) }
    fn run(&mut self, p: &Prog, binds: &[Cell]) -> Res<Outcome> {
        if p.steep && !stack::is_big() { return stack::big(|| self.run(p, binds)) }
        let mut o = Outcome { names: p.names.clone(), rows: vec![], is_query: !p.names.is_empty() };
        if let (Some(t), Kind::Select(s)) = (&p.takes, &p.kind) { if exec::look_up(self, s, t, binds, &mut o.rows)? { return Ok(o) } }
        let n = self.start(p, vec![], binds.into(), &mut |_, r| { o.rows.push(r.into()); Ok(true) }).inspect_err(|e| if !matches!(p.kind, Kind::Select(_)) && !matches!(e.how, Some(Conflict::Fail)) { self.world.changes = 0 })?;
        if !matches!(p.kind, Kind::Select(_)) { self.world.changes = n; }
        Ok(o)
    }
    /// Runs a program whose first registers are given, and returns how many rows it changed.
    fn start(&mut self, p: &Prog, frame: Vec<Cell>, binds: Rc<[Cell]>, sink: exec::Sink) -> Res<i64> {
        // triggers that set off triggers
        if self.depth > 15 && !stack::is_big() { return stack::big(|| self.start(p, frame, binds, sink)) }
        let mut run = Run::new(self, p.regs, binds, p.plans.clone());
        run.changing = !matches!(p.kind, Kind::Select(_));
        for (r, v) in run.regs.iter_mut().zip(frame) { *r = v }
        let n = match &p.kind { Kind::Select(s) => run.select(s, sink).map(|_| 0), Kind::Insert(i) => run.insert(i, sink), Kind::Change(c) => run.change(c, sink) };
        let n = match n { Ok(n) => n, Err(e) => {
            // OR FAIL keeps what was done before
            if e.how == Some(Conflict::Fail) && run.c.depth == 0 { let n = run.counted; run.c.world.total += n; run.c.world.changes = n }
            return Err(e)
        } };
        run.c.world.total += n;
        run.done();
        Ok(n)
    }
    /// A query of slopsql's own, such as looking for the parent of a row.
    fn inner(&mut self, sql: &str, db: usize, binds: &[Cell]) -> Res<Vec<Row>> {
        let key: Rc<str> = format!("{db}\0{sql}").into();
        let p = match self.cache.get(&key).filter(|p| p.gen == self.gen) { Some(p) => p.clone(), None => {
            let parse::Parsed { stmt: Some(s), .. } = parse::statement(sql, 0).map_err(|e| -> Err { Fault { code: 1, message: e.message, how: None }.into() })? else { return fail("nothing to run") };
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
