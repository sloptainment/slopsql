//! Tables, indexes, views and triggers, read from the text that SQLite keeps of them.
use super::ast::*;
use super::value::Aff;
use super::{fail, parse, Res};
use crate::sqlite::{Collation, Part};
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Debug)]
pub struct Col { pub name: String, pub ty: String, pub aff: Aff, pub coll: Collation, pub not_null: Option<Conflict>, /** and its text */ pub default: Option<(Expr, String)>, /** stored? */ pub gen: Option<(Expr, bool)>, /** place in the primary key, from 1 */ pub pk: usize }
#[derive(Debug, Clone)]
pub enum Key { Col(usize), Expr(Expr), Rowid }
#[derive(Debug, Clone)]
pub struct Index { pub name: String, pub root: u32, pub cols: Vec<(Key, Part)>, /** how many of them were asked for; the rest say which row it is */ pub own: usize, pub parts: Rc<[Part]>, pub unique: Option<Conflict>, pub filter: Option<Expr>, /** c, u or pk */ pub origin: &'static str, pub sql: Option<String> }
#[derive(Debug)]
pub struct Fk { pub f: Foreign, pub cols: Vec<usize> }
#[derive(Debug)]
pub struct Table {
    pub name: String, pub db: usize, pub root: u32, pub cols: Vec<Col>,
    /// the column that is the row id
    pub alias: Option<usize>, pub auto: bool, pub pk_conflict: Conflict,
    /// WITHOUT ROWID: the table is this index
    pub clustered: Option<Rc<Index>>, pub strict: bool,
    /// which column is at each place of a stored record
    pub stored: Vec<usize>,
    pub indexes: Vec<Rc<Index>>, pub checks: Vec<(Option<String>, Expr, String)>, pub fks: Vec<Fk>,
    pub view: Option<(Vec<String>, Rc<Select>)>, pub triggers: Vec<Rc<Trigger>>, pub sql: String,
}
impl Table {
    pub fn col(&self, n: &str) -> Option<usize> { self.cols.iter().position(|c| c.name.eq_ignore_ascii_case(n)) }
    pub fn pk(&self) -> Vec<usize> { let mut v: Vec<usize> = (0..self.cols.len()).filter(|i| self.cols[*i].pk > 0).collect(); v.sort_by_key(|i| self.cols[*i].pk); v }
    pub fn generated(&self) -> bool { self.cols.iter().any(|c| c.gen.is_some()) }
}
#[derive(Debug, Default)]
pub struct Schema { pub tables: HashMap<String, Rc<Table>>, /** in the order they were made */ pub names: Vec<String> }

pub fn collation(n: &str) -> Res<Collation> { Ok(match &n.to_ascii_uppercase()[..] { "BINARY" => Collation::Binary, "NOCASE" => Collation::NoCase, "RTRIM" => Collation::Rtrim, _ => return fail(format!("no such collation sequence: {n}")) }) }
/// About how much room a column takes, by SQLite's count: 1 is an integer.
fn room(ty: &str) -> i32 {
    let u = ty.to_ascii_uppercase();
    if u.is_empty() { return 1 }
    if matches!(&u[..], "TEXT" | "BLOB" | "ANY") { return if u == "ANY" { 1 } else { 5 } }
    let (chars, text, blob) = (u.contains("CHAR"), u.contains("TEXT") || u.contains("CLOB"), u.contains("BLOB"));
    if u.contains("INT") || !(chars || text || blob) { return 1 }
    // the number in VARCHAR(20)
    let digits = |s: &str| s.find(|c: char| c.is_ascii_digit()).map(|i| s[i..].bytes().take_while(u8::is_ascii_digit).fold(0i32, |n, c| n.saturating_mul(10).saturating_add((c - b'0') as i32)));
    let v = if chars { digits(&u[u.find("CHAR").unwrap_or(0)..]).unwrap_or(0) } else if blob && !text { match u.split_once("BLOB") { Some((_, r)) if r.starts_with('(') => digits(r).unwrap_or(0), _ => 16 } } else { 16 };
    (v / 4 + 1).min(255)
}
/// Ten times the binary logarithm, as SQLite rounds it.
fn log(x: i32) -> i32 {
    let (mut x, mut y) = (x, 40);
    if x < 8 { if x < 2 { return 0 } while x < 8 { y -= 10; x <<= 1 } } else { while x > 255 { y += 40; x >>= 4 } while x > 15 { y += 10; x >>= 1 } }
    [0, 2, 3, 5, 6, 7, 8, 9][x as usize & 7] + y - 10
}
impl Table {
    /// The size of a row, and that of an entry of an index, for comparing them.
    pub fn row_room(&self) -> i32 { log((self.cols.iter().map(|c| room(&c.ty)).sum::<i32>() + self.alias.is_none() as i32) * 4) }
    pub fn key_room(&self, ix: &Index) -> i32 { log(ix.cols.iter().map(|(k, _)| match k { Key::Col(c) => room(&self.cols[*c].ty), _ => 1 }).sum::<i32>() * 4) }
}
pub fn collation_name(c: Collation) -> &'static str { match c { Collation::Binary => "BINARY", Collation::NoCase => "NOCASE", Collation::Rtrim => "RTRIM" } }
pub fn same(a: &str, b: &str) -> bool { a.eq_ignore_ascii_case(b) }

/// A term of an index: a column, perhaps with COLLATE, or an expression.
fn part(t: &Term, cols: &[Col], table: &str) -> Res<(Key, Part)> {
    let (mut e, mut c) = (&t.e, None);
    if let Ex::Collate(x, n) = &e.k { c = Some(collation(n)?); e = x }
    let name = match &e.k { Ex::Id(n, _) if n.len() == 1 => Some(n[0].clone()), Ex::Lit(crate::sqlite::Cell::Text(t)) => Some(String::from_utf8_lossy(t).into_owned()), _ => None };
    if let Some(n) = name {
        let Some(i) = cols.iter().position(|c| same(&c.name, &n)) else { return fail(if table.is_empty() { format!("no such column: {n}") } else { format!("table {table} has no column named {n}") }) };
        return Ok((Key::Col(i), Part { collation: c.unwrap_or(cols[i].coll), desc: t.desc }));
    }
    Ok((Key::Expr(e.clone()), Part { collation: c.unwrap_or(Collation::Binary), desc: t.desc }))
}
fn finish(name: String, root: u32, mut cols: Vec<(Key, Part)>, unique: Option<Conflict>, filter: Option<Expr>, origin: &'static str, sql: Option<String>, cluster: Option<&Index>) -> Index {
    let own = cols.len();
    match cluster {
        None => cols.push((Key::Rowid, Part::default())),
        Some(c) => for (k, p) in &c.cols[..c.own] { if let Key::Col(i) = k { if !cols.iter().any(|(k, q)| matches!(k, Key::Col(j) if j == i) && q.collation == p.collation) { cols.push((Key::Col(*i), Part { desc: p.desc && origin == "c", ..*p })) } } }, // in the indexes that come with a table SQLite leaves DESC out
    }
    Index { name, root, parts: cols.iter().map(|c| c.1).collect(), own, cols, unique, filter, origin, sql }
}

/// Makes a table from its CREATE statement. `roots` finds the root page of its own indexes.
pub fn table(c: &CreateTable, text: &str, db: usize, root: u32, roots: &dyn Fn(&str) -> u32) -> Res<Table> {
    let mut cols: Vec<Col> = vec![];
    let mut t = Table { name: c.name.clone(), db, root, cols: vec![], alias: None, auto: false, pk_conflict: Conflict::Abort, clustered: None, strict: c.strict, stored: vec![], indexes: vec![], checks: vec![], fks: vec![], view: None, triggers: vec![], sql: text.into() };
    let mut keys: Vec<(Vec<Term>, Option<Conflict>, bool)> = vec![];
    let words = |e: &Expr| text.get(e.at.0..e.at.1).unwrap_or("").to_string();
    let mut pk = false;
    let mut one_pk = || { if pk { return fail(format!("table \"{}\" has more than one primary key", c.name)) } pk = true; Ok(()) };
    for d in &c.cols {
        if cols.iter().any(|x| same(&x.name, &d.name)) { return fail(format!("duplicate column name: {}", d.name)) }
        let mut x = Col { name: d.name.clone(), ty: d.ty.clone(), aff: Aff::of(&d.ty), coll: Collation::Binary, not_null: None, default: None, gen: None, pk: 0 };
        if c.strict {
            let u = d.ty.to_ascii_uppercase();
            if !["INT", "INTEGER", "REAL", "TEXT", "BLOB", "ANY"].contains(&&u[..]) { return fail(if u.is_empty() { format!("missing datatype for {}.{}", c.name, d.name) } else { format!("unknown datatype for {}.{}: \"{}\"", c.name, d.name, d.ty) }) }
            if u == "ANY" { x.aff = Aff::Blob }
        }
        for (n, k) in &d.cons {
            let me = || vec![Term { e: Expr { k: Ex::Id(vec![d.name.clone()], false), at: (0, 0) }, desc: false, nulls: None }];
            match k {
                ColCon::Primary(desc, how, auto) => {
                    one_pk()?;
                    if d.ty.eq_ignore_ascii_case("INTEGER") && !desc && !c.without { t.alias = Some(cols.len()); t.auto = *auto; t.pk_conflict = how.unwrap_or(Conflict::Abort); x.pk = 1 }
                    else { if *auto { return fail("AUTOINCREMENT is only allowed on an INTEGER PRIMARY KEY") } let mut m = me(); m[0].desc = *desc; keys.push((m, *how, true)) }
                }
                ColCon::NotNull(how) => x.not_null = Some(how.unwrap_or(Conflict::Abort)),
                ColCon::Unique(how) => keys.push((me(), *how, false)),
                ColCon::Check(e) => t.checks.push((n.clone(), e.clone(), words(e))),
                ColCon::Default(e) => x.default = Some((e.clone(), words(e))),
                ColCon::Collate(n) => x.coll = collation(n)?,
                ColCon::References(f) => t.fks.push(Fk { f: f.clone(), cols: vec![cols.len()] }),
                ColCon::Generated(e, s) => x.gen = Some((e.clone(), *s)),
            }
        }
        cols.push(x);
    }
    if cols.iter().all(|c| c.gen.is_some()) { return fail("must have at least one non-generated column") }
    for (n, k) in &c.cons {
        match k {
            TabCon::Primary(v, how, auto) => {
                one_pk()?;
                let one = match &v[..] { [x] => match part(x, &cols, &c.name)?.0 { Key::Col(i) if cols[i].ty.eq_ignore_ascii_case("INTEGER") && !c.without => Some(i), _ => None }, _ => None };
                match one { Some(i) => { t.alias = Some(i); t.auto = *auto; t.pk_conflict = how.unwrap_or(Conflict::Abort); cols[i].pk = 1 } None => { if *auto { return fail("AUTOINCREMENT is only allowed on an INTEGER PRIMARY KEY") } keys.push((v.clone(), *how, true)) } }
            }
            TabCon::Unique(v, how) => keys.push((v.clone(), *how, false)),
            TabCon::Check(e) => t.checks.push((n.clone(), e.clone(), words(e))),
            TabCon::Foreign(f) => {
                let v = f.cols.iter().map(|n| cols.iter().position(|c| same(&c.name, n)).map_or_else(|| fail(format!("unknown column \"{n}\" in foreign key definition")), Ok)).collect::<Res<Vec<_>>>()?;
                if !f.refs.is_empty() && f.refs.len() != v.len() { return fail(if v.len() == 1 { format!("foreign key on {} should reference only one column of table {}", f.cols[0], f.table) } else { "number of columns in foreign key does not match the number of columns in the referenced table".into() }) }
                t.fks.push(Fk { f: f.clone(), cols: v });
            }
        }
    }
    if c.without && !keys.iter().any(|k| k.2) { return fail(format!("PRIMARY KEY missing on table {}", c.name)) }
    let mut n = 0;
    let mut own: Vec<(Vec<(Key, Part)>, Option<Conflict>, bool, String)> = vec![];
    for (v, how, primary) in keys {
        let p = v.iter().map(|x| match part(x, &cols, &c.name)? { (Key::Expr(_), _) => fail("expressions prohibited in PRIMARY KEY and UNIQUE constraints"), k => Ok(k) }).collect::<Res<Vec<_>>>()?;
        if primary { for (i, (k, _)) in p.iter().enumerate() { if let Key::Col(j) = k { if cols[*j].pk == 0 { cols[*j].pk = i + 1 } if (c.without || c.strict) && cols[*j].not_null.is_none() { cols[*j].not_null = Some(Conflict::Abort) } } } }
        // one that says the same again needs no index
        let twin = |q: &(Vec<(Key, Part)>, Option<Conflict>, bool, String)| q.0.len() == p.len() && q.0.iter().zip(&p).all(|(a, b)| matches!((&a.0, &b.0), (Key::Col(x), Key::Col(y)) if x == y) && a.1.collation == b.1.collation);
        if let Some(i) = own.iter().position(twin) { if primary { own[i].2 = true } if own[i].1.is_none() { own[i].1 = how } continue }
        if p.len() == 1 && t.alias.is_some_and(|a| matches!(p[0].0, Key::Col(i) if i == a)) { continue }
        n += 1;
        own.push((p, how, primary, format!("sqlite_autoindex_{}_{n}", c.name)));
    }
    if c.without {
        let i = own.iter().position(|k| k.2).expect("checked");
        let (mut p, how, _, name) = own.remove(i);
        let mut seen = vec![];
        p.retain(|(k, _)| if let Key::Col(i) = k { let new = !seen.contains(i); seen.push(*i); new } else { true });
        let len = p.len();
        t.stored = p.iter().filter_map(|k| if let Key::Col(i) = k.0 { Some(i) } else { None }).collect();
        let rest: Vec<usize> = (0..cols.len()).filter(|i| !t.stored.contains(i) && !matches!(cols[*i].gen, Some((_, false)))).collect();
        t.stored.extend(rest);
        t.clustered = Some(Rc::new(Index { name, root, own: len, parts: p.iter().map(|c| c.1).collect(), cols: p, unique: Some(how.unwrap_or(Conflict::Abort)), filter: None, origin: "pk", sql: None }));
    } else { t.stored = (0..cols.len()).filter(|i| !matches!(cols[*i].gen, Some((_, false)))).collect() }
    for (p, how, primary, name) in own { let root = roots(&name); t.indexes.push(Rc::new(finish(name, root, p, Some(how.unwrap_or(Conflict::Abort)), None, if primary { "pk" } else { "u" }, None, t.clustered.as_deref()))) }
    t.cols = cols;
    Ok(t)
}
pub fn index(c: &CreateIndex, text: &str, root: u32, t: &Table) -> Res<Index> {
    let cols = c.cols.iter().map(|x| part(x, &t.cols, "")).collect::<Res<Vec<_>>>()?;
    Ok(finish(c.name.clone(), root, cols, c.unique.then_some(Conflict::Abort), c.filter.clone(), "c", Some(text.into()), t.clustered.as_deref()))
}

/// Reads a whole schema. `db` is its number, and `strict` refuses entries that make no sense.
/// `plain`: a file so old that DESC in its indexes means nothing.
pub fn load(entries: &[crate::sqlite::Entry], db: usize, plain: bool) -> Res<Schema> {
    let mut s = Schema::default();
    let roots = |n: &str| entries.iter().find(|e| e.kind == "index" && same(&e.name, n)).map_or(0, |e| e.root);
    let bad = |e: &crate::sqlite::Entry, m: String| super::Fault { code: 11, message: format!("malformed database schema ({}) - {m}", e.name), how: None }.into();
    let read = |e: &crate::sqlite::Entry| -> Res<Option<Stmt>> { match &e.sql { Some(q) => parse::statement(q, 0).map(|p| p.stmt).map_err(|x| bad(e, x.message)), None => Ok(None) } };
    let mut build: Vec<(String, Table)> = vec![];
    for e in entries {
        match (&e.kind[..], read(e)) {
            ("table", Ok(Some(Stmt::CreateTable(c)))) => build.push((e.name.to_lowercase(), table(&c, e.sql.as_deref().unwrap_or(""), db, e.root, &roots)?)),
            ("view", Ok(Some(Stmt::CreateView { name, cols, q, .. }))) => build.push((e.name.to_lowercase(), Table { name, db, root: 0, cols: vec![], alias: None, auto: false, pk_conflict: Conflict::Abort, clustered: None, strict: false, stored: vec![], indexes: vec![], checks: vec![], fks: vec![], view: Some((cols, q)), triggers: vec![], sql: e.sql.clone().unwrap_or_default() })),
            ("index" | "trigger", _) => {}
            // a virtual table or something newer: the rest of the file is still good
            _ => {}
        }
    }
    for e in entries {
        let Some((_, t)) = build.iter_mut().find(|t| t.0 == e.table.to_lowercase()) else { continue };
        match (&e.kind[..], read(e)?) { ("index", Some(Stmt::CreateIndex(c))) => { let i = index(&c, e.sql.as_deref().unwrap_or(""), e.root, t).map_err(|x| bad(e, x.message.clone()))?; t.indexes.push(Rc::new(i)) } ("trigger", Some(Stmt::CreateTrigger { t: g, .. })) => t.triggers.push(Rc::new(*g)), _ => {} }
    }
    for (n, mut t) in build {
        if plain {
            let up = |ix: &Rc<Index>| { let mut ix = (**ix).clone(); for c in &mut ix.cols { c.1.desc = false } ix.parts = ix.cols.iter().map(|c| c.1).collect(); Rc::new(ix) };
            t.indexes = t.indexes.iter().map(up).collect();
            t.clustered = t.clustered.as_ref().map(up);
        }
        s.names.push(n.clone());
        s.tables.insert(n, Rc::new(t));
    }
    Ok(s)
}
