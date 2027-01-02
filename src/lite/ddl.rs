//! CREATE, DROP, ALTER and the rest that changes a schema.
use super::ast::*;
use super::plan::*;
use super::schema::*;
use super::value::*;
use super::{fail, parse, Conn, Outcome, Res};
use crate::sqlite::{decode, encode, Cell, File};
use std::rc::Rc;

/// Words of a statement with their places: whether each can be a name, its text, start and end.
fn words(s: &str) -> Vec<(bool, String, usize, usize)> {
    let b = s.as_bytes();
    let (mut i, mut v) = (0, vec![]);
    while i < b.len() {
        let c = s[i..].chars().next().expect("in range");
        let a = i;
        if c.is_whitespace() { i += c.len_utf8(); continue }
        if s[i..].starts_with("--") { i += s[i..].find('\n').unwrap_or(b.len() - i); continue }
        if s[i..].starts_with("/*") { i += s[i + 2..].find("*/").map_or(b.len() - i, |k| k + 4); continue }
        if matches!(c, '"' | '`' | '[' | '\'') {
            let close = if c == '[' { ']' } else { c };
            i += 1;
            let mut t = String::new();
            while let Some(d) = s[i..].chars().next() { i += d.len_utf8(); if d == close { if close != ']' && s[i..].starts_with(close) { t.push(d); i += 1 } else { break } } else { t.push(d) } }
            v.push((c != '\'', t, a, i));
            continue;
        }
        if c.is_alphanumeric() || c == '_' || !c.is_ascii() { while let Some(d) = s[i..].chars().next().filter(|d| d.is_alphanumeric() || *d == '_' || *d == '$' || !d.is_ascii()) { i += d.len_utf8() } v.push((!c.is_ascii_digit(), s[a..i].into(), a, i)); continue }
        i += c.len_utf8();
        v.push((false, c.into(), a, i));
    }
    v
}
fn quoted(n: &str) -> String { format!("\"{}\"", n.replace('"', "\"\"")) }
/// Writes `to` wherever `hit` says so.
fn rewrite(s: &str, to: &str, hit: impl Fn(&[(bool, String, usize, usize)], usize) -> bool) -> String {
    let w = words(s);
    let (mut o, mut at) = (String::new(), 0);
    for i in 0..w.len() { if w[i].0 && hit(&w, i) { o += &s[at..w[i].2]; o += to; at = w[i].3 } }
    o + &s[at..]
}
/// Where the definitions in a CREATE TABLE start and end, commas left out; and where its columns stop.
fn pieces(s: &str) -> (Vec<(usize, usize)>, usize) {
    let w = words(s);
    let (mut depth, mut v, mut from) = (0, vec![], 0);
    for x in &w { match &x.1[..] { "(" if !x.0 => { depth += 1; if depth == 1 { from = x.3 } } ")" if !x.0 => { depth -= 1; if depth == 0 { v.push((from, x.2)); break } } "," if !x.0 && depth == 1 => { v.push((from, x.2)); from = x.3 } _ => {} } }
    let con = |p: &(usize, usize)| words(&s[p.0..p.1]).first().is_some_and(|w| ["CONSTRAINT", "PRIMARY", "UNIQUE", "CHECK", "FOREIGN"].iter().any(|k| same(k, &w.1)) && s[p.0..].trim_start().starts_with(|c: char| c.is_ascii_alphabetic()));
    let n = v.iter().position(con).unwrap_or(v.len());
    (v, n)
}

impl Conn {
    fn free(&self, db: usize, name: &str) -> Res<()> {
        if name.to_lowercase().starts_with("sqlite_") { return fail(format!("object name reserved for internal use: {name}")) }
        if let Some(t) = self.dbs[db].schema.tables.get(&name.to_lowercase()) { return fail(format!("{} {} already exists", if t.view.is_some() { "view" } else { "table" }, t.name)) }
        if self.index(Some(db), name).is_some() { return fail(format!("there is already an index named {name}")) }
        Ok(())
    }
    fn index(&self, db: Option<usize>, name: &str) -> Option<(Rc<Table>, Rc<Index>)> { self.dbs.iter().enumerate().filter(|(i, _)| db.is_none_or(|d| d == *i)).find_map(|(_, d)| d.schema.tables.values().find_map(|t| t.indexes.iter().find(|i| same(&i.name, name)).map(|i| (t.clone(), i.clone())))) }
    fn changed(&mut self, db: usize) -> Res<()> { self.dbs[db].file.schema_changed()?; self.reload(db) }

    pub(super) fn define(&mut self, s: Stmt, text: &str) -> Res<Outcome> {
        // the words from the name on, which SQLite keeps as they were
        let rest = |name: &str| -> String { let w = words(text); let i = w.iter().position(|x| x.1 == name && !(x.0 && ["CREATE", "TABLE", "INDEX", "VIEW", "TRIGGER", "TEMP", "TEMPORARY", "UNIQUE", "IF", "NOT", "EXISTS"].iter().any(|k| same(k, &x.1)) && text[x.2..].starts_with(name) && w.iter().filter(|y| y.1 == name).count() > 1)).unwrap_or(0); text[w[i].2..].trim_end().trim_end_matches(';').trim_end().to_string() };
        let pick = |c: &Conn, temp: bool, db: &Option<String>| -> Res<usize> { if temp { if db.as_ref().is_some_and(|d| !same(d, "temp")) { return fail("temporary table name must be unqualified") } return Ok(1) } db.as_ref().map_or(Ok(0), |d| c.db(d)) };
        match s {
            Stmt::CreateTable(mut c) => {
                let db = pick(self, c.temp, &c.db)?;
                if let Err(e) = self.free(db, &c.name) { if c.quiet && self.dbs[db].schema.tables.contains_key(&c.name.to_lowercase()) { return Ok(Outcome::default()) } return Err(e) }
                self.writing(db)?;
                let mut sql = format!("CREATE TABLE {}", rest(&c.name));
                let query = c.query.take();
                let (mut rows, mut plan) = (vec![], None);
                if let Some(q) = &query {
                    let p = self.compile(&Stmt::Select(q.clone()), text, None, 0, false, None)?;
                    let super::Kind::Select(s) = &p.kind else { unreachable!() };
                    let mut names: Vec<String> = vec![];
                    for n in &s.names { let mut m = n.clone(); let mut k = 0; while names.iter().any(|x| same(x, &m)) { k += 1; m = format!("{n}:{k}") } names.push(m) }
                    let ty = |m: &Meta| match m.aff { Some(Aff::Text) => "TEXT", Some(Aff::Numeric) => "NUM", Some(Aff::Integer) => "INT", Some(Aff::Real) => "REAL", _ => "" };
                    let plain = |n: &str| n.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !n.starts_with(|c: char| c.is_ascii_digit()) && !n.is_empty() && !parse::WORDS.iter().any(|w| same(w, n));
                    let cols: Vec<String> = names.iter().zip(&s.meta).map(|(n, m)| { let n = if plain(n) { n.clone() } else { quoted(n) }; let t = ty(m); if t.is_empty() { n } else { format!("{n} {t}") } }).collect();
                    let ident = |n: &str| n.len() + 2 + n.matches('"').count();
                    let long = ident(&c.name) + names.iter().map(|n| ident(n) + 5).sum::<usize>() >= 50;
                    sql = format!("CREATE TABLE {}({}{}{})", if plain(&c.name) { c.name.clone() } else { quoted(&c.name) }, if long { "\n  " } else { "" }, cols.join(if long { ",\n  " } else { "," }), if long { "\n" } else { "" });
                    if p.schema { self.start(&p, vec![], Rc::from([]), &mut |_, r| { rows.push(super::Row::from(r)); Ok(true) })?; }
                    let Ok(parse::Parsed { stmt: Some(Stmt::CreateTable(d)), .. }) = parse::statement(&sql, 0) else { return fail("cannot make a table of this") };
                    c = d;
                    if !p.schema { plan = Some(p) }
                }
                let t = table(&c, &sql, db, 0, &|_| 0)?;
                // generated columns, CHECKs and the like must make sense now
                self.try_table(&t)?;
                let f = &mut self.dbs[db].file;
                let root = f.create("table", &c.name, &c.name, Some(&sql))?;
                for ix in &t.indexes { f.create("index", &ix.name, &c.name, None)?; }
                if t.auto && !self.dbs[db].schema.tables.contains_key("sqlite_sequence") { self.dbs[db].file.create("table", "sqlite_sequence", "sqlite_sequence", Some("CREATE TABLE sqlite_sequence(name,seq)"))?; }
                let aff: Vec<Aff> = t.cols.iter().map(|c| c.aff).collect();
                let (mut rec, mut id) = (vec![], 0);
                let mut add = |c: &mut Conn, r: &[Cell]| { let v: Vec<Cell> = r.iter().zip(&aff).map(|(c, a)| apply(c.clone(), *a)).collect(); rec.clear(); crate::sqlite::encode_into(v.iter(), false, &mut rec); id += 1; c.dbs[db].file.insert(root, id, &rec) };
                for r in rows { add(self, &r)? }
                if let Some(super::Prog { kind: super::Kind::Select(s), regs, plans, .. }) = plan {
                    let (mut run, mut n) = (super::Run::new(self, regs, Rc::from([]), plans), 0);
                    let mut fill = run.c.dbs[db].file.fill();
                    if run.records(&s, &aff, &mut |run, rec| { n += 1; run.c.dbs[db].file.fill_row(&mut fill, n, rec).map_err(Into::into) })? { run.c.dbs[db].file.filled(root, fill)? } else { run.select(&s, &mut |run, r| { add(run.c, r)?; Ok(true) })? }
                }
                self.reload(db)?;
            }
            Stmt::CreateIndex(c) => {
                let t = match &c.db { Some(d) => { let d = self.db(d)?; self.table(Some(&self.dbs[d].name.clone()), &c.table)? } None => self.table(None, &c.table)? };
                let db = t.db;
                if c.quiet && self.index(Some(db), &c.name).is_some() { return Ok(Outcome::default()) }
                if t.view.is_some() { return fail("views may not be indexed") }
                if t.name.starts_with("sqlite_") { return fail(format!("table {} may not be indexed", t.name)) }
                if let Some((_, i)) = self.index(Some(db), &c.name) { return fail(format!("index {} already exists", i.name)) }
                if self.dbs[db].schema.tables.contains_key(&c.name.to_lowercase()) { return fail(format!("there is already a table named {}", c.name)) }
                self.free(db, &c.name)?;
                self.writing(db)?;
                for k in &c.cols {
                    if k.e.has_query() { return fail("subqueries prohibited in index expressions") }
                    let mut dot = false;
                    k.e.each(&mut |e| dot |= matches!(&e.k, Ex::Id(n, _) if n.len() > 1));
                    if dot { return fail("the \".\" operator prohibited in index expressions") }
                }
                if c.filter.as_ref().is_some_and(|f| f.has_query()) { return fail("subqueries prohibited in partial index WHERE clauses") }
                let sql = format!("CREATE {}INDEX {}", if c.unique { "UNIQUE " } else { "" }, rest(&c.name));
                let ix = index(&c, &sql, 0, &t)?;
                self.dbs[db].file.create("index", &c.name, &t.name, Some(&sql))?;
                let _ = ix;
                self.reload(db)?;
                self.fill(db, &c.name)?;
            }
            Stmt::CreateView { temp, quiet, db, name, .. } => {
                let db = pick(self, temp, &db)?;
                if let Err(e) = self.free(db, &name) { if quiet { return Ok(Outcome::default()) } return Err(e) }
                self.writing(db)?;
                self.dbs[db].file.create("view", &name, &name, Some(&format!("CREATE VIEW {}", rest(&name))))?;
                self.reload(db)?;
            }
            Stmt::CreateTrigger { temp, quiet, db, t } => {
                if t.name.to_lowercase().starts_with("sqlite_") { return fail(format!("object name reserved for internal use: {}", t.name)) }
                let on = self.table(db.as_deref(), &t.table)?;
                let db = if temp { 1 } else { on.db };
                if let Some(old) = self.dbs[db].schema.tables.values().flat_map(|t| &t.triggers).find(|g| same(&g.name, &t.name)) { if quiet { return Ok(Outcome::default()) } return fail(format!("trigger {} already exists", old.name)) }
                match (on.view.is_some(), t.time) { (true, Time::Before | Time::After) => return fail(format!("cannot create {} trigger on view: {}", if t.time == Time::Before { "BEFORE" } else { "AFTER" }, on.name)), (false, Time::Instead) => return fail(format!("cannot create INSTEAD OF trigger on table: {}", on.name)), _ => {} }
                if on.name.starts_with("sqlite_") { return fail("cannot create trigger on system table") }
                self.writing(db)?;
                self.dbs[db].file.create("trigger", &t.name, &on.name, Some(&format!("CREATE TRIGGER {}", rest(&t.name))))?;
                self.reload(db)?;
            }
            Stmt::Drop(kind, quiet, db, name) => {
                let d = db.as_ref().map(|d| self.db(d)).transpose()?;
                let missing = |k: &str| if quiet { Ok(Outcome::default()) } else { fail(format!("no such {k}: {}{name}", db.as_ref().map_or(String::new(), |d| format!("{d}.")))) };
                let low = name.to_lowercase();
                match kind {
                    "index" => {
                        let Some((t, i)) = self.index(d, &name) else { return missing("index") };
                        if i.sql.is_none() { return fail("index associated with UNIQUE or PRIMARY KEY constraint cannot be dropped") }
                        self.writing(t.db)?;
                        let f = &mut self.dbs[t.db].file;
                        for e in f.schema()? { if e.kind == "index" && same(&e.name, &name) { f.drop_entry(&e)? } }
                        self.changed(t.db)?;
                    }
                    "trigger" => {
                        let Some(t) = self.dbs.iter().enumerate().filter(|(i, _)| d.is_none_or(|d| d == *i)).find(|(_, x)| x.schema.tables.values().any(|t| t.triggers.iter().any(|g| same(&g.name, &name)))).map(|x| x.0) else { return missing("trigger") };
                        self.writing(t)?;
                        let f = &mut self.dbs[t].file;
                        for e in f.schema()? { if e.kind == "trigger" && same(&e.name, &name) { f.drop_entry(&e)? } }
                        self.changed(t)?;
                    }
                    _ => {
                        let Some(t) = [1, 0].into_iter().chain(2..self.dbs.len()).filter(|i| d.is_none_or(|d| d == *i)).find_map(|i| self.dbs[i].schema.tables.get(&low).cloned()) else { return missing(kind) };
                        if t.view.is_some() != (kind == "view") { return fail(format!("use DROP {} to delete {} {}", if t.view.is_some() { "VIEW" } else { "TABLE" }, if t.view.is_some() { "view" } else { "table" }, t.name)) }
                        if low.starts_with("sqlite_") && low != "sqlite_stat1" { return fail(format!("table {} may not be dropped", t.name)) }
                        self.writing(t.db)?;
                        // rows that point to it must be dealt with as if its rows were deleted
                        if self.foreign_keys && t.view.is_none() && self.referenced(&t) { let n = self.dbs[t.db].name.clone(); let triggers = t.triggers.len(); let _ = triggers; match self.inner(&format!("DELETE FROM {}.{}", quoted(&n), quoted(&t.name)), t.db, &[]) { Err(e) if e.message.starts_with("foreign key mismatch") => {} r => { r?; } } self.settle_due()? }
                        let auto = self.dbs[t.db].schema.tables.get("sqlite_sequence").map(|s| s.root);
                        let f = &mut self.dbs[t.db].file;
                        for e in f.schema()? { if same(&e.table, &t.name) { f.drop_entry(&e)? } }
                        if let Some(r) = auto { let mut ids = vec![]; f.scan(r, &mut |id, b| { if matches!(decode(b)?.first(), Some(Text(n)) if same(&String::from_utf8_lossy(n), &t.name)) { ids.push(id) } Ok(true) })?; for i in ids { f.delete(r, i)?; } }
                        self.changed(t.db)?;
                    }
                }
            }
            Stmt::Alter(db, name, a) => { let t = self.table(db.as_deref(), &name)?; if t.name.starts_with("sqlite_") { return fail(format!("table {} may not be altered", t.name)) } self.writing(t.db)?; self.alter(&t, a)? }
            Stmt::Attach(f, n) => {
                let word = |c: &mut Conn, e: &Expr| -> Res<String> { if let Ex::Id(v, _) = &e.k { return Ok(v.join(".")) } let s = Stmt::Select(Rc::new(Select { first: Core::Values(vec![vec![e.clone()]]), ..Select::default() })); let p = c.compile(&s, "", None, 0, false, None)?; let mut o = String::new(); c.start(&p, vec![], Rc::from([]), &mut |_, r| { o = string(&r[0]); Ok(true) })?; Ok(o) };
                let (f, n) = (word(self, &f)?, word(self, &n)?);
                if self.tx { return fail("cannot ATTACH database within transaction") }
                if self.dbs.iter().any(|d| same(&d.name, &n)) { return fail(format!("database {n} is already in use")) }
                if self.dbs.len() >= 12 { return fail("too many attached databases - max 10") }
                let file = if f.is_empty() || f == ":memory:" { File::memory() } else { File::open(&f)? };
                self.dbs.push(super::Db { name: n, file, schema: Rc::default(), seen: None });
                self.gen += 1;
                self.refresh()?;
            }
            Stmt::Detach(e) => {
                let n = match &e.k { Ex::Id(v, _) => v.join("."), Ex::Lit(c) => string(c), _ => return fail("a database name was expected") };
                let Some(i) = self.dbs.iter().position(|d| same(&d.name, &n)) else { return fail(format!("no such database: {n}")) };
                if i < 2 { return fail(format!("cannot detach database {n}")) }
                if self.tx { return fail("cannot DETACH database within transaction") }
                self.dbs[i].file.end()?;
                self.dbs.remove(i);
                for d in &mut self.dbs { d.seen = None }
                self.refresh()?;
            }
            Stmt::Vacuum(n, into) => {
                if self.tx { return fail("cannot VACUUM from within a transaction") }
                let db = n.map_or(Ok(0), |n| self.db(&n))?;
                let copy = self.copied(db)?;
                match into {
                    None => { self.writing(db)?; if self.dbs[db].file.page_count() > 0 { self.dbs[db].file.adopt(copy); let all = self.dbs[db].file.schema()?; self.changed(db)?; if all.iter().any(|e| e.root == 0) { self.world.last = all.len() as i64 } } }
                    Some(e) => { let Ex::Lit(c) = &e.k else { return fail("non-text filename") }; let p = string(c); if std::fs::metadata(&p).is_ok_and(|m| m.len() > 0) { return fail("output file already exists") } let mut f = File::open(&p)?; f.begin_write()?; f.adopt(copy); for at in [60, 68] { let v = self.dbs[db].file.field(at); f.set_field(at, v) } f.commit()?; f.end()? }
                }
            }
            Stmt::Analyze(n) => self.analyze(n.as_deref())?,
            Stmt::Reindex(n) => {
                let all: Vec<(usize, String)> = self.dbs.iter().enumerate().flat_map(|(i, d)| d.schema.tables.values().flat_map(move |t| t.indexes.iter().filter(move |_| true).map(move |x| (i, t.name.clone(), x.name.clone())))).filter(|(_, t, x)| n.as_ref().is_none_or(|n| same(n, t) || same(n, x) || collation(n).is_ok())).map(|x| (x.0, x.2)).collect();
                if let Some(n) = &n { if all.is_empty() && self.table(None, n).is_err() && collation(n).is_err() { return fail("unable to identify the object to be reindexed") } }
                for (d, x) in all { self.writing(d)?; let root = self.index(Some(d), &x).expect("listed").1.root; self.dbs[d].file.clear(root)?; self.fill(d, &x)? }
            }
            _ => return fail("not supported yet"),
        }
        Ok(Outcome::default())
    }
    /// Compiles everything in a table's definition, to find mistakes.
    fn try_table(&mut self, t: &Table) -> Res<()> {
        let mut p = Planner::new(self, "".into());
        p.pure = true;
        let base = p.take(t.cols.len() + 1);
        let s = Scope { srcs: vec![table_src(t, base, t.name.clone(), None)], ..Scope::default() };
        for (_, e, _) in &t.checks { let x = p.x(e, &s)?; let mut bad = false; walk(&x, &mut |x| bad |= matches!(x, X::Sub(..) | X::Exists(_) | X::InSel(..))); if bad { return fail("subqueries prohibited in CHECK constraints") } }
        for c in &t.cols { if let Some((e, _)) = &c.gen { p.x(e, &s)?; } if let Some((e, _)) = &c.default { let none = Scope::default(); if p.x(e, &none).is_err() { return fail(format!("default value of column [{}] is not constant", c.name)) } } }
        Ok(())
    }
    /// Counts what is in tables and indexes, for SQLite's planner; slopsql's own has no use for it.
    fn analyze(&mut self, n: Option<&str>) -> Res<()> {
        let mut what: Vec<(usize, Rc<Table>, Option<String>)> = vec![];
        for (i, d) in self.dbs.iter().enumerate() {
            let whole = n.is_none_or(|n| same(n, &d.name));
            if n.is_none() && i == 1 { continue }
            for t in d.schema.tables.values().filter(|t| t.view.is_none() && !t.name.starts_with("sqlite_")) {
                if whole || n.is_some_and(|n| same(n, &t.name)) { what.push((i, t.clone(), None)) } else if let Some(x) = t.indexes.iter().find(|x| n.is_some_and(|n| same(n, &x.name))) { what.push((i, t.clone(), Some(x.name.clone()))) }
            }
        }
        let mut beside = None;
        if let Some(n) = n { if what.is_empty() && self.db(n).is_err() {
            beside = (0..self.dbs.len()).find(|i| ["sqlite_master", "sqlite_schema"].iter().any(|s| same(s, n)) || self.dbs[*i].schema.tables.contains_key(&n.to_lowercase()));
            if beside.is_none() { return fail(format!("no such table: {n}")) }
        } }
        let mut dbs: Vec<usize> = match n { Some(n) if self.db(n).is_ok() => vec![self.db(n)?], None => (0..self.dbs.len()).filter(|i| *i != 1).collect(), _ => what.iter().map(|w| w.0).chain(beside).collect() };
        dbs.dedup();
        for db in dbs {
            self.writing(db)?;
            if !self.dbs[db].schema.tables.contains_key("sqlite_stat1") { self.dbs[db].file.create("table", "sqlite_stat1", "sqlite_stat1", Some("CREATE TABLE sqlite_stat1(tbl,idx,stat)"))?; self.reload(db)? }
            let root = self.dbs[db].schema.tables["sqlite_stat1"].root;
            let f = &mut self.dbs[db].file;
            let mut old = vec![];
            f.scan(root, &mut |id, r| { let v = decode(r)?; if what.iter().any(|(i, t, x)| *i == db && matches!(&v[0], Cell::Text(n) if same(&String::from_utf8_lossy(n), &t.name)) && x.as_ref().is_none_or(|x| matches!(&v[1], Cell::Text(n) if same(&String::from_utf8_lossy(n), x)))) { old.push(id) } Ok(true) })?;
            for id in old { f.delete(root, id)?; }
            for (_, t, only) in what.iter().filter(|w| w.0 == db) {
                let mut whole = false;
                for x in t.clustered.iter().chain(t.indexes.iter().rev()) {
                    if only.as_ref().is_some_and(|o| !same(o, &x.name)) { continue }
                    let primary = t.clustered.as_ref().is_some_and(|c| Rc::ptr_eq(c, x));
                    whole |= x.filter.is_none();
                    // how many different values the first column has, the first two, and so on
                    let (mut rows, mut kinds, mut last) = (0u64, vec![0u64; x.own], vec![]);
                    f.scan_index(if primary { t.root } else { x.root }, &mut |k| {
                        let v = decode(k)?;
                        if v.len() < x.own { return Err(crate::sqlite::Error::Corrupt("an index entry is too short".into())) }
                        let same = if rows == 0 { 0 } else { (0..x.own).take_while(|i| crate::sqlite::compare(&v[*i], &last[*i], x.parts[*i].collation).is_eq()).count() };
                        for n in &mut kinds[same..] { *n += 1 }
                        rows += 1;
                        last = v;
                        Ok(true)
                    })?;
                    if rows == 0 { continue }
                    let mut stat = rows.to_string();
                    for n in kinds { let each = rows.div_ceil(n); stat += &format!(" {}", if each == 2 && rows * 10 <= n * 11 { 1 } else { each }) }
                    let id = f.last_rowid(root)?.unwrap_or(0) + 1;
                    f.insert(root, id, &encode(&[text(&t.name), text(if primary { &t.name } else { &x.name }), text(&stat)], false))?;
                }
                if !whole && only.is_none() { let n = f.count(t.root)?; if n > 0 { let id = f.last_rowid(root)?.unwrap_or(0) + 1; f.insert(root, id, &encode(&[text(&t.name), Null, text(&n.to_string())], false))? } }
            }
        }
        Ok(())
    }
    /// Fills an empty index from its table.
    fn fill(&mut self, db: usize, name: &str) -> Res<()> {
        let (t, ix) = self.index(Some(db), name).expect("just made");
        let mut p = Planner::new(self, "".into());
        (p.pure, p.home) = (true, Some(db));
        let base = p.take(t.cols.len() + 1);
        let s = Scope { srcs: vec![table_src(&t, base, t.name.clone(), None)], ..Scope::default() };
        let cols = ix.cols.iter().map(|(k, _)| Ok(match k { Key::Col(i) => X::Reg(base + i), Key::Rowid => X::Reg(base + t.cols.len()), Key::Expr(e) => p.x(e, &s)? })).collect::<Res<Vec<_>>>()?;
        let filter = ix.filter.as_ref().map(|f| p.x(f, &s)).transpose()?;
        let mut l = p.table_level(&t, base)?;
        l.fill_slots();
        let regs = p.regs;
        // keys as records in one buffer, with numbers that sort like their first two columns
        let (mut all, mut keys, mut key): (Vec<u8>, Vec<(u64, u64, usize, usize, bool)>, Vec<Cell>) = (vec![], vec![], vec![]);
        let (p0, p1) = (ix.parts[0], ix.parts.get(1).copied().unwrap_or_default());
        let plain = self.dbs[db].file.old_records();
        // where the columns are in a record, if they all are, and nothing has to be worked out
        let from: Option<Vec<Option<usize>>> = if filter.is_some() || t.clustered.is_some() { None } else { ix.cols.iter().map(|(k, _)| match k { Key::Rowid => Some(None), Key::Col(c) if Some(*c) == t.alias => Some(None), Key::Col(c) => t.stored.iter().position(|s| s == c).filter(|_| t.cols[*c].default.is_none()).map(Some), Key::Expr(_) => None }).collect() };
        if let Some(from) = from {
            let mut lay = vec![(0, 0); t.stored.len()];
            self.dbs[db].file.scan(t.root, &mut |id, d| {
                let n = crate::sqlite::layout(d, &mut lay)?;
                let rowid = Int(id);
                let at = all.len();
                crate::sqlite::compose(d, &lay[..n], from.iter().map(|p| match p { Some(p) => crate::sqlite::Piece::Column(*p), None => crate::sqlite::Piece::Value(&rowid) }), plain, &mut all);
                let col = |k: usize| match from.get(k) { None => Null, Some(None) => Int(id), Some(Some(p)) => if *p < n { crate::sqlite::value(lay[*p].0, crate::sqlite::body(d, lay[*p])) } else { Null } };
                let (x, y) = (col(0), col(1));
                keys.push((crate::sqlite::hint(&x, p0), crate::sqlite::hint(&y, p1), at, all.len(), crate::sqlite::exact(&x)));
                Ok(true)
            })?;
        } else {
        super::Run::new(self, regs, Rc::from([]), vec![]).read(&l, &mut |run| {
            if let Some(f) = &filter { if !run.holds(f)? { return Ok(true) } }
            key.clear();
            for x in &cols { let c = match x { X::Reg(r) => run.regs[*r].clone(), x => run.eval(x)? }; key.push(c) }
            let at = all.len();
            crate::sqlite::encode_into(key.iter(), plain, &mut all);
            keys.push((crate::sqlite::hint(&key[0], p0), key.get(1).map_or(0, |k| crate::sqlite::hint(k, p1)), at, all.len(), crate::sqlite::exact(&key[0])));
            Ok(true)
        })?;
        }
        let full = |a: &(u64, u64, usize, usize, bool), b: &(u64, u64, usize, usize, bool), n: usize| { let k = |x: &(u64, u64, usize, usize, bool)| decode(&all[x.2..x.3]).unwrap_or_default(); let (a, b) = (k(a), k(b)); crate::sqlite::compare_keys(&a[..n.min(a.len())], &b[..n.min(b.len())], &ix.parts) };
// with two whole numbers in front, and the second the row id, nothing else needs a look
        if keys.iter().all(|k| k.4) && ix.cols.len() == 2 && matches!(ix.cols[1].0, Key::Rowid) && { keys.sort_unstable_by_key(|k| (k.0 as u128) << 64 | k.1 as u128); keys.is_sorted_by(|a, b| (a.0, a.1) < (b.0, b.1)) } {} else { keys.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| if a.4 && b.4 && a.1 != b.1 { a.1.cmp(&b.1) } else { full(a, b, usize::MAX) })) }
        if ix.unique.is_some() { if let Some(_w) = keys.windows(2).find(|w| w[0].0 == w[1].0 && full(&w[0], &w[1], ix.own).is_eq() && !decode(&all[w[0].2..w[0].3]).unwrap_or_default()[..ix.own].iter().any(|c| matches!(c, Null))) { let c: Vec<String> = ix.cols[..ix.own].iter().filter_map(|k| if let Key::Col(i) = k.0 { Some(format!("{}.{}", t.name, t.cols[i].name)) } else { None }).collect(); return Err(super::Fault { code: 2067, message: format!("UNIQUE constraint failed: {}", if c.len() < ix.own { format!("index '{}'", ix.name) } else { c.join(", ") }), how: None }.into()) } }
        self.dbs[db].file.fill_index(ix.root, keys.iter().map(|k| (crate::sqlite::record_mark(&all[k.2..k.3], false, &ix.parts).unwrap_or(0), &all[k.2..k.3])))?;
        Ok(())
    }
    /// The whole database again, without gaps.
    fn copied(&mut self, db: usize) -> Res<File> {
        let mut n = File::memory();
        let schema = self.dbs[db].schema.clone();
        let f = &mut self.dbs[db].file;
        n.set_page_size(if f.page_count() > 0 { f.page_size() } else { 4096 });
        n.begin_write()?;
        // tables, then their indexes, as they were listed
        let mut all = f.schema()?;
        let first = all.iter().position(|e| e.kind == "table" && schema.tables.get(&e.name.to_lowercase()).is_some_and(|t| t.auto)).map(|i| all[i].name.clone());
        let place: Vec<usize> = all.iter().map(|e| { let of = if same(&e.name, "sqlite_sequence") { first.as_deref().unwrap_or("") } else { &e.table }; all.iter().position(|t| t.kind == "table" && same(&t.name, of)).unwrap_or(0) }).collect();
        let mut order: Vec<usize> = (0..all.len()).collect();
        order.sort_by_key(|i| { let e = &all[*i]; if e.root == 0 { (2, 0, 0) } else if e.kind == "index" && e.sql.is_some() { (1, 0, 0) } else { (0, place[*i], if same(&e.name, "sqlite_sequence") { 2 } else { (e.kind == "index") as usize }) } });
        for i in order {
            // made anew with the first table that needs it
            if same(&all[i].name, "sqlite_sequence") && first.is_none() { continue }
            let e = std::mem::take(&mut all[i]);
            let root = n.create(&e.kind, &e.name, &e.table, e.sql.as_deref())?;
            if e.root == 0 { continue }
            let parts = if e.kind == "index" { schema.tables.get(&e.table.to_lowercase()).and_then(|t| t.indexes.iter().find(|i| same(&i.name, &e.name))).map(|i| i.parts.clone()) } else { schema.tables.get(&e.name.to_lowercase()).and_then(|t| t.clustered.as_ref()).map(|c| c.parts.clone()) };
            match parts { Some(p) => { let mut all = vec![]; f.scan_index(e.root, &mut |k| { all.push(decode(k)?); Ok(true) })?; for k in all { n.insert_key(root, &k, &p)?; } } None if e.kind == "index" => return fail("an index that cannot be read"), None => { let mut all = vec![]; f.scan(e.root, &mut |id, r| { all.push((id, r.to_vec())); Ok(true) })?; for (id, r) in all { n.insert(root, id, &r)? } } }
        }
        n.commit()?;
        Ok(n)
    }
    /// Gives schema rows new text. `f` returns what changes, if anything: table name and SQL.
    fn retext(&mut self, db: usize, f: &dyn Fn(&crate::sqlite::Entry) -> Option<(String, String, Option<String>)>) -> Res<()> {
        let file = &mut self.dbs[db].file;
        for e in file.schema()? { if let Some((n, t, s)) = f(&e) { let x = |s: &str| text(s); file.insert(1, e.rowid, &encode(&[x(&e.kind), x(&n), x(&t), Int(e.root as i64), s.as_deref().map_or(Null, x)], false))? } }
        self.changed(db)
    }
    /// Every view and trigger must still make sense.
    fn recheck(&mut self, db: usize, what: &str) -> Res<()> {
        let s = self.dbs[db].schema.clone();
        for n in &s.names {
            let t = &s.tables[n];
            if let Some((_, q)) = &t.view { let q = Stmt::Select(q.clone()); if let Err(e) = self.compile(&q, "", None, 0, true, Some(db)) { return fail(format!("error in view {}{what}: {}", t.name, e.message)) } }
            for g in &t.triggers { if t.view.is_none() { if let Err(e) = self.trigger_ok(g, t) { return fail(format!("error in trigger {}{what}: {}", g.name, e.message)) } } }
        }
        Ok(())
    }
    fn alter(&mut self, t: &Rc<Table>, a: Alter) -> Res<()> {
        if t.view.is_some() { return fail(format!("{} {}", match a { Alter::Rename(_) => return fail(format!("view {} may not be altered", t.name)), Alter::Add(..) => "Cannot add a column to a view", _ => "cannot rename columns of view" }, if matches!(a, Alter::Add(..)) { String::new() } else { format!("\"{}\"", t.name) }).trim()) }
        let db = t.db;
        let old = t.name.clone();
        match a {
            Alter::Rename(to) => {
                if self.dbs[db].schema.tables.contains_key(&to.to_lowercase()) || self.index(Some(db), &to).is_some() { return fail(format!("there is already another table or index with this name: {to}")) }
                self.free(db, &to)?;
                let q = quoted(&to);
                self.retext(db, &|e| {
                    let sql = e.sql.as_ref()?;
                    let mine = same(&e.table, &old);
                    let hit = |w: &[(bool, String, usize, usize)], i: usize| {
                        if !same(&w[i].1, &old) { return false }
                        let before = |k: usize| i.checked_sub(k).map_or("", |j| &w[j].1);
                        let after = w.get(i + 1).map_or("", |x| &x.1);
                        if ["TABLE", "REFERENCES", "FROM", "JOIN", "INTO", "UPDATE", "EXISTS"].iter().any(|k| same(k, before(1))) { return true }
                        if same(before(1), "ON") && (e.kind == "index" || e.kind == "trigger" && i < 16) { return true }
                        after == "." || (before(1) == "," && matches!(&e.kind[..], "view" | "trigger")) || (before(1) == "." && e.kind != "table" && same(before(2), "main"))
                    };
                    let new = rewrite(sql, &q, hit);
                    let auto = e.name.strip_prefix(&format!("sqlite_autoindex_{old}_")).map(|k| format!("sqlite_autoindex_{to}_{k}"));
                    let n = if mine && e.kind == "table" { to.clone() } else { auto.unwrap_or(e.name.clone()) };
                    (mine || new != *sql).then(|| (n, if mine { to.clone() } else { e.table.clone() }, Some(new)))
                })?;
                // indexes without text of their own
                self.retext(db, &|e| { if e.sql.is_some() || !same(&e.table, &old) { return None } Some((e.name.strip_prefix(&format!("sqlite_autoindex_{old}_")).map_or(e.name.clone(), |k| format!("sqlite_autoindex_{to}_{k}")), to.clone(), None)) })?;
                if let Some(s) = self.dbs[db].schema.tables.get("sqlite_sequence").map(|s| s.root) { let f = &mut self.dbs[db].file; let mut all = vec![]; f.scan(s, &mut |id, b| { let v = decode(b)?; if matches!(&v[0], Text(n) if same(&String::from_utf8_lossy(n), &old)) { all.push((id, v)) } Ok(true) })?; for (id, mut v) in all { v[0] = text(&to); f.insert(s, id, &encode(&v, false))? } }
                self.recheck(db, " after rename")
            }
            Alter::RenameColumn(from, to) => {
                let Some(c) = t.col(&from) else { return fail(format!("no such column: \"{from}\"")) };
                if !same(&from, &to) && t.col(&to).is_some() { return fail(format!("duplicate column name: {to}")) }
                let from = t.cols[c].name.clone();
                let plain = to.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && parse::statement(&format!("SELECT 1 AS {to}"), 0).is_ok();
                let q = if plain { to.clone() } else { quoted(&to) };
                self.retext(db, &|e| {
                    let sql = e.sql.as_ref()?;
                    let w0 = words(sql);
                    if !same(&e.table, &old) && !w0.iter().any(|w| same(&w.1, &old)) { return None }
                    let refs = !same(&e.table, &old) && e.kind == "table";
                    let new = rewrite(sql, &q, |w, i| {
                        if !same(&w[i].1, &from) || w.get(i + 1).is_some_and(|x| x.1 == "(" || x.1 == ".") && !refs { return false }
                        if i.checked_sub(1).is_some_and(|j| ["TABLE", "ON", "INDEX", "AS", "REFERENCES", "VIEW", "TRIGGER"].iter().any(|k| same(k, &w[j].1))) { return false }
                        if refs { let mut d = 0; for j in (0..i).rev() { match &w[j].1[..] { ")" => d += 1, "(" => if d == 0 { return j >= 2 && same(&w[j - 1].1, &old) && same(&w[j - 2].1, "REFERENCES") } else { d -= 1 }, _ => {} } } return false }
                        true
                    });
                    (new != *sql).then(|| (e.name.clone(), e.table.clone(), Some(new)))
                })?;
                self.recheck(db, " after rename")
            }
            Alter::Add(c, sql) => {
                if t.col(&c.name).is_some() { return fail(format!("duplicate column name: {}", c.name)) }
                for (_, k) in &c.cons { match k { ColCon::Primary(..) => return fail("Cannot add a PRIMARY KEY column"), ColCon::Unique(_) => return fail("Cannot add a UNIQUE column"), ColCon::Generated(_, true) => return fail("cannot add a STORED column"), _ => {} } }
                let rows = self.dbs[db].file.count(t.root)? > 0;
                let default = c.cons.iter().find_map(|k| if let ColCon::Default(e) = &k.1 { Some(e) } else { None });
                let null = default.is_none_or(|e| matches!(e.k, Ex::Lit(Null)));
                if rows && !null && self.foreign_keys && c.cons.iter().any(|k| matches!(k.1, ColCon::References(..))) { return fail("Cannot add a REFERENCES column with non-NULL default value") }
                if rows && null && c.cons.iter().any(|k| matches!(k.1, ColCon::NotNull(_))) && !c.cons.iter().any(|k| matches!(k.1, ColCon::Generated(..))) { return fail("Cannot add a NOT NULL column with default value NULL") }
                if rows && default.is_some_and(|e| matches!(&e.k, Ex::Call(_)) || !(matches!(&e.k, Ex::Lit(_) | Ex::Un(..)) || matches!(&e.k, Ex::Id(n, false) if n.len() == 1 && (same(&n[0], "true") || same(&n[0], "false"))))) { return fail("Cannot add a column with non-constant default") }
                let (p, n) = pieces(&t.sql);
                let Some(end) = n.checked_sub(1).and_then(|i| p.get(i)).map(|p| p.1) else { return fail("cannot read the table's definition") };
                let new = format!("{}, {sql}{}", t.sql[..end].trim_end(), &t.sql[end..]);
                self.retext(db, &|e| (e.kind == "table" && same(&e.name, &old)).then(|| (e.name.clone(), e.table.clone(), Some(new.clone()))))?;
                let t = self.table(Some(&self.dbs[db].name.clone()), &old)?;
                self.try_table(&t)
            }
            Alter::Drop(n) => {
                let Some(c) = t.col(&n) else { return fail(format!("no such column: \"{n}\"")) };
                let why = if t.cols[c].pk > 0 { "PRIMARY KEY" } else if t.indexes.iter().any(|i| i.origin == "u" && i.cols[..i.own].iter().any(|k| matches!(k.0, Key::Col(x) if x == c))) { "UNIQUE" } else { "" };
                if !why.is_empty() { return fail(format!("cannot drop {why} column: \"{n}\"")) }
                if t.cols.len() == 1 { return fail(format!("cannot drop column \"{n}\": no other columns exist")) }
                let (p, k) = pieces(&t.sql);
                // take the comma before it, or for the first column the one after
                let (a, b) = if c > 0 { (p[c - 1].1, p[c].1) } else { (p[0].0, p[1].0) };
                let _ = k;
                let new = format!("{}{}", &t.sql[..a], t.sql[b..].trim_start_matches(if c > 0 { "" } else { " " }));
                self.retext(db, &|e| (e.kind == "table" && same(&e.name, &old)).then(|| (e.name.clone(), e.table.clone(), Some(new.clone()))))?;
                let now = self.table(Some(&self.dbs[db].name.clone()), &old).map_err(|e| super::Fault { message: format!("error in table {old} after drop column: {}", e.message), ..(*e.of).clone() }).map_err(super::Err::from)?;
                self.try_table(&now).map_err(|e| super::Fault { message: format!("error in table {old} after drop column: {}", e.message), ..(*e.of).clone() }).map_err(super::Err::from)?;
                self.recheck(db, " after drop column")?;
                if let Some(at) = t.stored.iter().position(|x| *x == c) {
                    let f = &mut self.dbs[db].file;
                    if let Some(k) = &t.clustered { let mut all = vec![]; f.scan_index(t.root, &mut |b| { all.push(decode(b)?); Ok(true) })?; f.clear(t.root)?; for mut r in all { if at < r.len() { r.remove(at); } f.insert_key(t.root, &r, &k.parts)?; } }
                    else { let mut all = vec![]; f.scan(t.root, &mut |id, b| { all.push((id, decode(b)?)); Ok(true) })?; for (id, mut r) in all { if at < r.len() { r.remove(at); f.insert(t.root, id, &encode(&r, false))? } } }
                }
                Ok(())
            }
        }
    }
    pub(super) fn explain(&mut self, s: &Stmt, sql: &str) -> Res<Outcome> {
        let mut rows: Vec<super::Row> = vec![];
        let mut say = |s: String| { let n = rows.len() as i64 + 2; rows.push([Int(n), Int(0), Int(0), text(s)].into()) };
        fn level(l: &Level, say: &mut dyn FnMut(String)) {
            let name = match &l.src { Source::Table(t) => t.name.clone(), Source::Query(_) => "(subquery)".into(), Source::Cte(_) => "(cte)".into(), Source::Func(n, _) => n.to_string() };
            let t = if let Source::Table(t) = &l.src { Some(t) } else { None };
            say(match &l.access {
                Access::Scan(_) | Access::RowidRange(None, None, _) => format!("SCAN {name}"),
                Access::Rowid(_) | Access::RowidIn(..) => format!("SEARCH {name} USING INTEGER PRIMARY KEY (rowid=?)"),
                Access::RowidRange(a, b, _) => format!("SEARCH {name} USING INTEGER PRIMARY KEY ({})", [a.as_ref().map(|_| "rowid>?"), b.as_ref().map(|_| "rowid<?")].into_iter().flatten().collect::<Vec<_>>().join(" AND ")),
                Access::Index { ix, eq, lo, hi, covers, .. } => {
                    let col = |i: usize| match &ix.cols[i].0 { Key::Col(c) => t.expect("a table").cols[*c].name.clone(), Key::Rowid => "rowid".into(), Key::Expr(_) => "<expr>".into() };
                    let mut w: Vec<String> = (0..eq.len()).map(|i| format!("{}=?", col(i))).collect();
                    if lo.is_some() { w.push(format!("{}>?", col(eq.len()))) }
                    if hi.is_some() { w.push(format!("{}<?", col(eq.len()))) }
                    let cluster = t.and_then(|t| t.clustered.as_ref()).is_some_and(|c| Rc::ptr_eq(c, ix));
                    let using = if cluster { "PRIMARY KEY".to_string() } else { format!("{}INDEX {}", if *covers { "COVERING " } else { "" }, ix.name) };
                    if w.is_empty() { if cluster { format!("SCAN {name}") } else { format!("SCAN {name} USING {using}") } } else { format!("SEARCH {name} USING {using} ({})", w.join(" AND ")) }
                }
                Access::Hash(k) => format!("SEARCH {name} USING AUTOMATIC COVERING INDEX ({})", k.iter().map(|k| format!("{}=?", t.and_then(|t| t.cols.get(k.0)).map_or("column".into(), |c| c.name.clone()))).collect::<Vec<_>>().join(" AND ")),
            });
        }
        fn core(c: &Core_, say: &mut dyn FnMut(String)) { if c.levels.is_empty() { say("SCAN CONSTANT ROW".into()) } for l in &c.levels { level(l, say) } if c.group.as_ref().is_some_and(|g| !g.keys.is_empty()) { say("USE TEMP B-TREE FOR GROUP BY".into()) } if c.distinct { say("USE TEMP B-TREE FOR DISTINCT".into()) } }
        if let Stmt::Select(_) | Stmt::Insert(_) | Stmt::Update(_) | Stmt::Delete(_) = s {
            let p = self.compile(s, sql, None, 0, false, None)?;
            if let super::Kind::Select(s) = &p.kind { match &s.body { Body::Values(_) => say("SCAN CONSTANT ROW".into()), Body::Core(c) => core(c, &mut say), Body::Compound(c, r) => { core(c, &mut say); for (_, c) in r { core(c, &mut say) } } } if !s.order.is_empty() { say("USE TEMP B-TREE FOR ORDER BY".into()) } }
        }
        Ok(Outcome { names: ["id", "parent", "notused", "detail"].map(String::from).into(), rows, is_query: true })
    }
}
