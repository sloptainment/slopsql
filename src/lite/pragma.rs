//! PRAGMAs, and the functions that return tables.
use super::ast::{Action, Conflict};
use super::schema::*;
use super::value::*;
use super::{fail, Conn, Outcome, Res, Row};
use crate::sqlite::{compare_keys, decode, Cell};
use std::rc::Rc;

/// PRAGMAs that return rows about something, also as `pragma_…` functions.
const TABLES: &[(&str, &[(&str, bool)])] = &[
    ("pragma_table_info", &[("cid", false), ("name", false), ("type", false), ("notnull", false), ("dflt_value", false), ("pk", false), ("arg", true), ("schema", true)]),
    ("pragma_table_xinfo", &[("cid", false), ("name", false), ("type", false), ("notnull", false), ("dflt_value", false), ("pk", false), ("hidden", false), ("arg", true), ("schema", true)]),
    ("pragma_table_list", &[("schema", false), ("name", false), ("type", false), ("ncol", false), ("wr", false), ("strict", false), ("arg", true)]),
    ("pragma_index_list", &[("seq", false), ("name", false), ("unique", false), ("origin", false), ("partial", false), ("arg", true), ("schema", true)]),
    ("pragma_index_info", &[("seqno", false), ("cid", false), ("name", false), ("arg", true), ("schema", true)]),
    ("pragma_index_xinfo", &[("seqno", false), ("cid", false), ("name", false), ("desc", false), ("coll", false), ("key", false), ("arg", true), ("schema", true)]),
    ("pragma_foreign_key_list", &[("id", false), ("seq", false), ("table", false), ("from", false), ("to", false), ("on_update", false), ("on_delete", false), ("match", false), ("arg", true), ("schema", true)]),
    ("pragma_database_list", &[("seq", false), ("name", false), ("file", false)]),
    ("pragma_collation_list", &[("seq", false), ("name", false)]),
    ("pragma_foreign_key_check", &[("table", false), ("rowid", false), ("parent", false), ("fkid", false), ("arg", true), ("schema", true)]),
    ("pragma_integrity_check", &[("integrity_check", false), ("arg", true)]),
    ("pragma_quick_check", &[("quick_check", false), ("arg", true)]),
    ("pragma_compile_options", &[("compile_options", false)]),
    ("json_each", &[("key", false), ("value", false), ("type", false), ("atom", false), ("id", false), ("parent", false), ("fullkey", false), ("path", false), ("json", true), ("root", true)]),
    ("json_tree", &[("key", false), ("value", false), ("type", false), ("atom", false), ("id", false), ("parent", false), ("fullkey", false), ("path", false), ("json", true), ("root", true)]),
    ("generate_series", &[("value", false), ("start", true), ("stop", true), ("step", true)]),
];
pub fn table(n: &str) -> Option<&'static str> { TABLES.iter().find(|t| t.0 == n && n.starts_with("pragma_")).map(|t| t.0) }
pub fn columns(n: &str) -> &'static [(&'static str, bool)] { TABLES.iter().find(|t| t.0 == n).expect("listed").1 }

pub fn rows(c: &mut Conn, n: &str, a: &[Cell]) -> Res<Vec<Vec<Cell>>> {
    if n == "generate_series" {
        if a.iter().any(|c| matches!(c, Null)) { return Ok(vec![]) }
        let (x, y, s) = (a.first().map_or(0, to_int), a.get(1).map_or(4294967295, to_int), a.get(2).map_or(1, to_int));
        let s = if s == 0 { 1 } else { s };
        let (mut v, mut i) = (vec![], x);
        while if s > 0 { i <= y } else { i >= y } { v.push(vec![Int(i), Int(x), Int(y), Int(s)]); let Some(j) = i.checked_add(s) else { break }; i = j }
        return Ok(v);
    }
    let arg = a.first().map(string);
    let schema = a.get(1).map(string);
    let want = columns(n).len();
    let mut v = c.facts(&n[7..], schema.as_deref(), arg.as_deref())?;
    for r in &mut v { for x in [arg.as_ref(), schema.as_ref()] { if r.len() < want { r.push(x.map_or(Null, text)) } } }
    Ok(v)
}
fn action(a: Action) -> Cell { text(match a { Action::None => "NO ACTION", Action::Restrict => "RESTRICT", Action::Null => "SET NULL", Action::Default => "SET DEFAULT", Action::Cascade => "CASCADE" }) }

impl Conn {
    fn facts(&mut self, n: &str, db: Option<&str>, arg: Option<&str>) -> Res<Vec<Vec<Cell>>> {
        let none = || Ok(vec![]);
        let find = |c: &Conn| -> Option<Rc<Table>> { c.table(db, arg?).ok() };
        let index = |c: &Conn| -> Option<(Rc<Table>, Rc<Index>)> { let a = arg?; c.dbs.iter().filter(|d| db.is_none_or(|n| same(n, &d.name))).find_map(|d| d.schema.tables.values().find_map(|t| t.indexes.iter().chain(&t.clustered).find(|i| same(&i.name, a)).map(|i| (t.clone(), i.clone())))) };
        Ok(match n {
            "table_info" | "table_xinfo" => {
                let Some(t) = find(self) else { return none() };
                let cols = self.columns_of(&t)?;
                let x = n == "table_xinfo";
                let mut k = -1;
                cols.into_iter().filter_map(|(c, hidden)| { if hidden > 0 && !x { return None } k += 1; let mut r = vec![Int(k), text(&c.0), text(&c.1), int(c.2), c.3.map_or(Null, text), Int(c.4)]; if x { r.push(Int(hidden)) } Some(r) }).collect()
            }
            "table_list" => {
                let mut v = vec![];
                for i in 0..self.dbs.len() {
                    if db.is_some_and(|n| !same(n, &self.dbs[i].name)) { continue }
                    let s = self.dbs[i].schema.clone();
                    let d = self.dbs[i].name.clone();
                    for n in s.names.iter().rev() { let t = &s.tables[n]; if arg.is_some_and(|a| !same(a, &t.name)) { continue } let k = self.columns_of(t)?.len(); v.push(vec![text(&d), text(&t.name), text(if t.view.is_some() { "view" } else { "table" }), Int(k as i64), int(t.clustered.is_some()), int(t.strict)]) }
                    let m = if i == 1 { "sqlite_temp_schema" } else { "sqlite_schema" };
                    if arg.is_none_or(|a| same(a, m)) { v.push(vec![text(&d), text(m), text("table"), Int(5), Int(0), Int(0)]) }
                }
                v
            }
            "index_list" => { let Some(t) = find(self) else { return none() }; t.indexes.iter().rev().chain(&t.clustered).enumerate().map(|(i, x)| vec![Int(i as i64), text(&x.name), int(x.unique.is_some()), text(x.origin), int(x.filter.is_some())]).collect() }
            "index_info" | "index_xinfo" => {
                let Some((t, x)) = index(self) else { return none() };
                let all = n == "index_xinfo";
                let of = |k: &Key| match k { Key::Col(c) => (Int(*c as i64), text(&t.cols[*c].name)), Key::Rowid => (Int(-1), Null), Key::Expr(_) => (Int(-2), Null) };
                let mut v: Vec<Vec<Cell>> = x.cols.iter().take(if all { usize::MAX } else { x.own }).enumerate().map(|(i, (k, p))| { let (c, n) = of(k); let mut r = vec![Int(i as i64), c, n]; if all { r.extend([int(p.desc), text(collation_name(p.collation)), int(i < x.own)]) } r }).collect();
                if all && x.origin == "pk" && t.clustered.as_ref().is_some_and(|c| Rc::ptr_eq(c, &x)) { for c in &t.stored[x.own..] { v.push(vec![Int(v.len() as i64), Int(*c as i64), text(&t.cols[*c].name), Int(0), text("BINARY"), Int(0)]) } }
                v
            }
            "foreign_key_list" => { let Some(t) = find(self) else { return none() }; t.fks.iter().rev().enumerate().flat_map(|(i, f)| f.cols.iter().enumerate().map(move |(k, c)| (i, f, k, *c))).map(|(i, f, k, c)| vec![Int(i as i64), Int(k as i64), text(&f.f.table), text(&t.cols[c].name), f.f.refs.get(k).map_or(Null, text), action(f.f.update), action(f.f.delete), text("NONE")]).collect() }
            "database_list" => self.dbs.iter().enumerate().filter(|(i, d)| *i != 1 || !d.schema.names.is_empty()).map(|(i, d)| vec![Int(i as i64), text(&d.name), text(std::fs::canonicalize(d.file.path()).map_or(String::new(), |p| p.display().to_string()))]).collect(),
            "collation_list" => ["RTRIM", "NOCASE", "BINARY"].iter().enumerate().map(|(i, n)| vec![Int(i as i64), text(n)]).collect(),
            "compile_options" => vec![vec![text("THREADSAFE=0")]],
            "foreign_key_check" => {
                let mut v = vec![];
                for i in 0..self.dbs.len() {
                    if db.is_some_and(|n| !same(n, &self.dbs[i].name)) { continue }
                    let s = self.dbs[i].schema.clone();
                    for n in &s.names {
                        let t = &s.tables[n];
                        if arg.is_some_and(|a| !same(a, &t.name)) { continue }
                        for (k, f) in t.fks.iter().enumerate() {
                            let q = |s: &str| format!("\"{}\"", s.replace('"', "\"\""));
                            let cols: Vec<String> = f.cols.iter().map(|c| q(&t.cols[*c].name)).collect();
                            let nulls = cols.iter().map(|c| format!("c.{c} IS NOT NULL")).collect::<Vec<_>>().join(" AND ");
                            let id = if t.clustered.is_some() { "NULL" } else { "c.rowid" };
                            let sql = match s.tables.get(&f.f.table.to_lowercase()) { None => format!("SELECT {id} FROM {} AS c WHERE {nulls}", q(&t.name)), Some(p) => { let refs = if f.f.refs.is_empty() { p.pk().iter().map(|c| p.cols[*c].name.clone()).collect() } else { f.f.refs.clone() }; if refs.len() != cols.len() { return fail(format!("foreign key mismatch - \"{}\" referencing \"{}\"", t.name, p.name)) } format!("SELECT {id} FROM {} AS c WHERE {nulls} AND NOT EXISTS (SELECT 1 FROM {} AS p WHERE {})", q(&t.name), q(&p.name), refs.iter().zip(&cols).map(|(r, c)| format!("p.{} = c.{c}", q(r))).collect::<Vec<_>>().join(" AND ")) } };
                            for r in self.inner(&sql, i, &[])? { v.push(vec![text(&t.name), r[0].clone(), text(&f.f.table), Int((t.fks.len() - 1 - k) as i64)]) }
                        }
                    }
                }
                v
            }
            "integrity_check" | "quick_check" => { let mut bad = vec![]; for i in 0..self.dbs.len() { if db.is_none_or(|n| same(n, &self.dbs[i].name)) { self.verify(i, arg, &mut bad)? } } if bad.is_empty() { bad.push("ok".into()) } bad.into_iter().map(|b: String| vec![text(b)]).collect() }
            _ => return none(),
        })
    }
    /// Name, type, NOT NULL, default and key place of each column, and whether it is hidden.
    #[allow(clippy::type_complexity)]
    fn columns_of(&mut self, t: &Rc<Table>) -> Res<Vec<((String, String, bool, Option<String>, i64), i64)>> {
        if let Some((cols, q)) = &t.view {
            let p = self.compile(&super::Stmt::Select(q.clone()), &t.sql, None, 0, true, Some(t.db))?;
            let super::Kind::Select(s) = &p.kind else { unreachable!() };
            return Ok(s.names.iter().enumerate().map(|(i, n)| { let ty = match s.meta[i].aff { Some(Aff::Text) => "TEXT", Some(Aff::Integer) => "INTEGER", Some(Aff::Numeric) => "NUM", Some(Aff::Real) => "REAL", _ => "" }; ((cols.get(i).unwrap_or(n).clone(), ty.into(), false, None, 0), 0) }).collect());
        }
        Ok(t.cols.iter().map(|c| ((c.name.clone(), c.ty.clone(), c.not_null.is_some(), c.default.as_ref().map(|d| d.1.clone()), c.pk as i64), c.gen.as_ref().map_or(0, |g| if g.1 { 3 } else { 2 }))).collect())
    }
    /// Every row in every index and nothing else, and constraints that hold.
    fn verify(&mut self, db: usize, only: Option<&str>, bad: &mut Vec<String>) -> Res<()> {
        let s = self.dbs[db].schema.clone();
        for n in &s.names {
            let t = &s.tables[n];
            if t.view.is_some() || only.is_some_and(|o| o.parse::<i64>().is_err() && !same(o, &t.name)) { continue }
            for ix in t.indexes.iter().chain(&t.clustered) {
                let mut last: Option<Vec<Cell>> = None;
                let mut k = 0u64;
                let r = self.dbs[db].file.scan_index(ix.root, &mut |b| {
                    let v = decode(b)?;
                    k += 1;
                    if let Some(l) = &last { let o = compare_keys(l, &v, &ix.parts); if !o.is_lt() { bad.push(format!("row {k} out of order in index {}", ix.name)) } else if ix.unique.is_some() && !v[..ix.own.min(v.len())].iter().any(|c| matches!(c, Null)) && compare_keys(&l[..ix.own.min(l.len())], &v[..ix.own.min(v.len())], &ix.parts).is_eq() { bad.push(format!("non-unique entry in index {}", ix.name)) } }
                    last = Some(v);
                    Ok(bad.len() < 100)
                });
                if let Err(e) = r { bad.push(e.to_string()); continue }
                if ix.filter.is_none() && t.clustered.is_none() { let m = self.dbs[db].file.count(t.root)?; if m != k { bad.push(format!("wrong # of entries in index {}", ix.name)) } }
            }
            if t.clustered.is_none() { if let Err(e) = self.dbs[db].file.scan(t.root, &mut |_, b| decode(b).map(|_| true)) { bad.push(e.to_string()) } }
            for c in t.cols.iter().filter(|c| c.not_null.is_some()) { let q = |s: &str| format!("\"{}\"", s.replace('"', "\"\"")); for _ in self.inner(&format!("SELECT 1 FROM {} WHERE {} IS NULL", q(&t.name), q(&c.name)), db, &[])? { bad.push(format!("NULL value in {}.{}", t.name, c.name)) } }
        }
        Ok(())
    }
    pub(super) fn pragma(&mut self, db: Option<String>, n: &str, v: Option<String>) -> Res<Outcome> {
        let on = |v: &str| match &v.to_ascii_lowercase()[..] { "on" | "yes" | "true" | "full" | "extra" => true, v => v.parse::<i64>().is_ok_and(|i| i != 0) };
        let one = |c: Cell| Ok(Outcome { names: [n.to_string()].into(), rows: vec![Row::from([c])], is_query: true });
        let none = || Ok(Outcome::default());
        let full = format!("pragma_{n}");
        if let Some(t) = TABLES.iter().find(|t| t.0 == full) {
            let names = t.1.iter().filter(|c| !c.1).map(|c| c.0.to_string()).collect::<Vec<_>>();
            return self.turn(|c| { let mut rows = c.facts(n, db.as_deref(), v.as_deref())?; for r in &mut rows { r.truncate(names.len()) } Ok(Outcome { names: names.into(), rows: rows.into_iter().map(Row::from).collect(), is_query: true }) });
        }
        let i = db.as_ref().map_or(Ok(0), |d| self.db(d))?;
        match n {
            "user_version" | "application_id" | "schema_version" => {
                let at = match n { "user_version" => 60, "application_id" => 68, _ => 40 };
                match v {
                    None => self.turn(|c| one(Int(c.dbs[i].file.field(at) as i32 as i64))),
                    Some(v) => self.turn(|c| { c.writing(i)?; c.dbs[i].file.set_field(at, to_int(&text(&v)) as i32 as u32); none() }),
                }
            }
            "foreign_keys" => { if let Some(v) = v { if !self.tx { self.foreign_keys = on(&v) } return none() } one(int(self.foreign_keys)) }
            "defer_foreign_keys" => { if let Some(v) = v { self.defer = on(&v); return none() } one(int(self.defer)) }
            "recursive_triggers" => { if let Some(v) = v { self.recursive = on(&v); return none() } one(int(self.recursive)) }
            "ignore_check_constraints" => { if let Some(v) = v { self.no_check = on(&v); return none() } one(int(self.no_check)) }
            "query_only" => { if let Some(v) = v { self.read_only = on(&v); return none() } one(int(self.read_only)) }
            "case_sensitive_like" => { if let Some(v) = v { self.world.case = on(&v) } none() }
            "busy_timeout" => { if let Some(v) = v { self.set_patience(std::time::Duration::from_millis(to_int(&text(&v)).max(0) as u64)) } Ok(Outcome { names: ["timeout".into()].into(), rows: vec![Row::from([Int(self.dbs[0].file.patience.as_millis() as i64)])], is_query: true }) }
            "encoding" => { if v.is_some() { return none() } one(text("UTF-8")) }
            "page_size" => { if let Some(v) = v { self.dbs[i].file.set_page_size(to_int(&text(&v)).max(0) as usize); return none() } self.turn(|c| one(Int(c.dbs[i].file.page_size() as i64))) }
            "page_count" => self.turn(|c| one(Int(c.dbs[i].file.page_count() as i64))),
            "freelist_count" => self.turn(|c| one(Int(c.dbs[i].file.field(36) as i64))),
            "data_version" => self.turn(|c| one(Int(c.dbs[i].file.field(24) as i64))),
            "auto_vacuum" => { if v.is_some() { return none() } self.turn(|c| one(Int(match (c.dbs[i].file.field(52), c.dbs[i].file.field(64)) { (0, _) => 0, (_, 0) => 1, _ => 2 }))) }
            "journal_mode" => {
                // commits go through a rollback journal; a file marked for WAL keeps its mark
                let wal = self.turn(|c| Ok(c.dbs[i].file.is_wal()))?;
                one(text(if self.dbs[i].file.in_memory() { "memory" } else if wal { "wal" } else { "delete" }))
            }
            "synchronous" => {
                let Some(v) = v else { return one(Int(self.dbs[i].file.sync as i64)) };
                if self.tx { return fail("Safety level may not be changed inside a transaction") }
                self.dbs[i].file.sync = match &v.to_ascii_lowercase()[..] { "off" | "no" | "false" => 0, "on" | "yes" | "true" | "normal" => 1, "full" => 2, "extra" => 3, v => match v.parse::<i64>() { Ok(n) if n & 7 <= 3 => (n & 7) as u8, _ => 1 } };
                none()
            }
            "wal_checkpoint" => Ok(Outcome { names: ["busy", "log", "checkpointed"].map(String::from).into(), rows: vec![Row::from([Int(0), Int(-1), Int(-1)])], is_query: true }),
            "optimize" | "shrink_memory" | "incremental_vacuum" | "analysis_limit" => none(),
            "max_page_count" => one(Int(4294967294)),
            // settings that change nothing here, but are remembered
            "cache_size" | "temp_store" | "mmap_size" | "locking_mode" | "secure_delete" | "cache_spill" | "threads" | "soft_heap_limit" | "hard_heap_limit" | "journal_size_limit" | "wal_autocheckpoint" | "automatic_index" | "cell_size_check" | "checkpoint_fullfsync" | "fullfsync" | "legacy_alter_table" | "legacy_file_format" | "read_uncommitted" | "reverse_unordered_selects" | "trusted_schema" | "writable_schema" => {
                let base = match n { "cache_size" => "-2000", "locking_mode" => "normal", "journal_size_limit" => "-1", "wal_autocheckpoint" => "1000", "automatic_index" | "trusted_schema" => "1", _ => "0" };
                let quiet = !matches!(n, "mmap_size" | "locking_mode" | "secure_delete" | "journal_size_limit" | "wal_autocheckpoint");
                if let Some(v) = v { let v = if n == "locking_mode" { v.to_ascii_lowercase() } else if v.parse::<i64>().is_ok() { v } else { int(on(&v)).pipe(|c| string(&c)) }; self.settings.insert(n.into(), v); if quiet { return none() } }
                let v = self.settings.get(n).cloned().unwrap_or(base.into());
                one(v.parse::<i64>().map_or(text(&v), Int))
            }
            _ => none(),
        }
    }
    /// Does a trigger still compile?
    pub(super) fn trigger_ok(&mut self, g: &super::Trigger, t: &Rc<Table>) -> Res<()> { self.trigger(g, t, None).map(|_| ()) }
}
trait Pipe: Sized { fn pipe<T>(self, f: impl FnOnce(Self) -> T) -> T { f(self) } }
impl Pipe for Cell {}
#[allow(dead_code)]
fn unused(_: Conflict) {}
