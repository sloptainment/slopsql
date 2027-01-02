//! INSERT, UPDATE and DELETE: constraints, conflicts, triggers and foreign keys.
use super::ast::*;
use super::bulk::{Sheet, Where};
use super::exec::{as_rowid, Run, Sink};
use super::plan::*;
use super::schema::*;
use super::value::*;
use super::{fail, parse, Conn, Err, Fault, Kind, Prog, Res};
use crate::sqlite::{compare_start, decode, encode, encode_into, Cell, Collation, Cursor, Node};
use std::rc::Rc;

/// Which row of a table.
#[derive(Clone, Debug)]
pub enum Id { Row(i64), Key(Vec<Cell>) }
/// A foreign key's values that had no parent when last seen.
#[derive(Clone)]
pub struct Due { child: Rc<Table>, fk: usize, vals: Vec<Cell> }
struct Keys { cols: Vec<X>, filter: Option<X> }
/// What it takes to write to a table. `new` and `old` are where its rows go in the registers.
pub struct Target { t: Rc<Table>, new: usize, old: usize, made: Vec<(usize, X)>, defaults: Vec<Option<X>>, checks: Vec<(String, X)>, new_keys: Vec<Keys>, old_keys: Vec<Keys>, /** reads a whole row into `old` */ whole: Level, /** no unique index, and rows have ids */ open: bool, /** for each foreign key: the table it refers to by row id */ elders: Vec<Option<u32>> }
pub struct InsertPlan { to: Target, or: Option<Conflict>, from: Option<Sel>, /** for each column, its place in the source */ places: Vec<Option<usize>>, rowid: Option<usize>, upserts: Vec<UpsertPlan>, excluded: usize, ret: Option<Ret>, /** the source does not read the table, so rows can go in as they come */ stream: bool, /** nothing about the table needs more than the values themselves */ direct: bool }
struct UpsertPlan { /** the row id, or an index, or any */ on: Option<Option<usize>>, any: bool, set: Option<(Vec<(usize, X)>, Option<X>)> }
pub struct ChangePlan { to: Target, or: Option<Conflict>, source: Core_, order: Vec<Sort>, limit: Option<X>, offset: Option<X>, /** `None` deletes; the last column is the row id */ set: Option<Vec<(usize, X)>>, /** evaluated while the source is read */ early: bool, ret: Option<Ret>, width: usize, lean: Option<Lean> }
/// How to change rows one by one with no more than what the change is about.
struct Lean { /** for each place in the record: the column, if its old value is needed */ need: Vec<(usize, bool)>, /** for each place: the column, if it is set */ put: Vec<Option<usize>>, /** the columns set */ cols: Vec<usize>, /** is there anything that they must obey? */ rules: bool, /** the indexes that this may change */ touch: Vec<usize>, /** while the table is being read */ stream: bool, /** foreign keys have no part in it */ free: bool }
struct Ret { out: Vec<X>, names: Vec<String> }
impl InsertPlan { pub fn ret_names(&self) -> Vec<String> { self.ret.as_ref().map_or(vec![], |r| r.names.clone()) } pub fn db(&self) -> usize { self.to.t.db } }
impl ChangePlan { /** is it about a few rows by key? */ pub fn short(&self) -> bool { super::exec::few(&self.source) } pub fn ret_names(&self) -> Vec<String> { self.ret.as_ref().map_or(vec![], |r| r.names.clone()) } pub fn db(&self) -> usize { self.to.t.db } }

fn constraint(code: i32, m: String, how: Conflict) -> Err { Fault { code, message: m, how: Some(how) }.into() }

impl Planner<'_> {
    fn target(&mut self, t: &Rc<Table>) -> Res<Target> {
        let n = t.cols.len() + 1;
        let (new, old) = (self.take(n), self.take(n));
        let none = Scope::default();
        let scope = |base| Scope { srcs: vec![table_src(t, base, t.name.clone(), None)], ..Scope::default() };
        let (pure, home) = (std::mem::replace(&mut self.pure, true), self.home.replace(t.db));
        let r = (|| {
            let defaults = t.cols.iter().map(|c| c.default.as_ref().map(|(e, _)| self.x(e, &none)).transpose()).collect::<Res<Vec<_>>>()?;
            let checks = t.checks.iter().map(|(n, e, text)| Ok((n.clone().unwrap_or(text.clone()), self.x(e, &scope(new))?))).collect::<Res<Vec<_>>>()?;
            let mut keys = |base: usize| -> Res<Vec<Keys>> {
                t.indexes.iter().map(|ix| Ok(Keys { cols: ix.cols.iter().map(|(k, _)| Ok(match k { Key::Col(i) => X::Reg(base + i), Key::Rowid => X::Reg(base + t.cols.len()), Key::Expr(e) => self.x(e, &scope(base))? })).collect::<Res<_>>()?, filter: ix.filter.as_ref().map(|f| self.x(f, &scope(base))).transpose()? })).collect()
            };
            let (new_keys, old_keys) = (keys(new)?, keys(old)?);
            let mut whole = self.table_level(t, old)?;
            whole.fill_slots();
            Ok(Target { t: t.clone(), new, old, made: self.generated(t, new, false)?, defaults, checks, new_keys, old_keys, whole, open: t.clustered.is_none() && t.view.is_none() && t.indexes.iter().all(|i| i.unique.is_none()), elders: t.fks.iter().map(|f| { let p = self.c.dbs[t.db].schema.tables.get(&f.f.table.to_lowercase())?; (f.cols.len() == 1 && p.alias.is_some() && self.c.refs(t, f, p).ok()? == [p.alias?]).then_some(p.root) }).collect() })
        })();
        (self.pure, self.home) = (pure, home);
        r
    }
    fn ret(&mut self, ret: &[Out], t: &Table, base: usize, alias: Option<&String>, frame: Option<&Scope>) -> Res<Option<Ret>> {
        if ret.is_empty() { return Ok(None) }
        let s = Scope { srcs: vec![table_src(t, base, alias.cloned().unwrap_or(t.name.clone()), None)], up: frame, ..Scope::default() };
        let (mut out, mut names) = (vec![], vec![]);
        for o in ret {
            match o {
                Out::Star => for (i, c) in t.cols.iter().enumerate() { out.push(X::Reg(base + i)); names.push(c.name.clone()) },
                Out::Of(_) => return fail("RETURNING may not use \"TABLE.*\" wildcards"),
                Out::Expr(e, n) => { out.push(self.x(e, &s)?); names.push(n.clone().unwrap_or_else(|| match &e.k { Ex::Id(v, _) => t.col(&v[v.len() - 1]).map_or(v[v.len() - 1].clone(), |i| t.cols[i].name.clone()), _ => self.sql.get(e.at.0..e.at.1).unwrap_or("").into() })) }
            }
        }
        Ok(Some(Ret { out, names }))
    }
    fn writable(&mut self, db: Option<&str>, name: &str, event: u8) -> Res<Rc<Table>> {
        let home = self.home.map(|h| self.c.dbs[h].name.clone());
        let t = self.c.table(db.or(home.as_deref()), name)?;
        if t.root == 1 { return fail(format!("table {} may not be modified", t.name)) }
        if t.view.is_some() {
            if !t.triggers.iter().any(|g| g.time == Time::Instead && matches!((&g.event, event), (Event::Insert, 0) | (Event::Update(_), 1) | (Event::Delete, 2))) { return fail(format!("cannot modify {} because it is a view", t.name)) }
            return self.as_table(&t);
        }
        Ok(t)
    }
    /// A view with the columns its query has, for INSTEAD OF triggers.
    fn as_table(&mut self, t: &Rc<Table>) -> Res<Rc<Table>> {
        let (cols, q) = t.view.as_ref().expect("a view");
        let keep = (self.regs, self.pure, self.home);
        let s = { self.pure = true; self.home = Some(t.db); let sql = std::mem::replace(&mut self.sql, t.sql.as_str().into()); let r = self.select(q, None); self.sql = sql; (self.regs, self.pure, self.home) = keep; r? };
        let names = if cols.is_empty() { s.names.clone() } else { cols.clone() };
        let cols = names.into_iter().zip(&s.meta).map(|(name, m)| Col { name, ty: String::new(), aff: m.aff.unwrap_or(Aff::Blob), coll: Collation::Binary, not_null: None, default: None, gen: None, pk: 0 }).collect::<Vec<_>>();
        Ok(Rc::new(Table { name: t.name.clone(), db: t.db, root: 0, stored: (0..cols.len()).collect(), cols, alias: None, auto: false, pk_conflict: Conflict::Abort, clustered: None, strict: false, indexes: vec![], checks: vec![], fks: vec![], view: t.view.clone(), triggers: t.triggers.clone(), sql: t.sql.clone() }))
    }
    pub fn insert(&mut self, i: &Insert, frame: Option<&Scope>) -> Res<InsertPlan> {
        let t = self.writable(i.db.as_deref(), &i.table, 0)?;
        let to = self.target(&t)?;
        let (mut places, mut rowid) = (vec![None; t.cols.len()], None);
        let open: Vec<usize> = (0..t.cols.len()).filter(|k| t.cols[*k].gen.is_none()).collect();
        if i.cols.is_empty() { for (p, c) in open.iter().enumerate() { places[*c] = Some(p) } } else {
            for (p, n) in i.cols.iter().enumerate() {
                match t.col(n) {
                    Some(c) => { if t.cols[c].gen.is_some() { return fail(format!("cannot INSERT into generated column \"{}\"", t.cols[c].name)) } if places[c].is_none() { places[c] = Some(p) } }
                    None if ["rowid", "oid", "_rowid_"].iter().any(|w| same(w, n)) && t.clustered.is_none() => rowid = Some(p),
                    None => return fail(format!("table {} has no column named {n}", t.name)),
                }
            }
        }
        let mut stream = false;
        let from = match &i.from {
            None => { places = vec![None; t.cols.len()]; None }
            Some(q) => {
                let mut q2 = (**q).clone();
                if !i.with.is_empty() { q2.with = i.with.iter().cloned().chain(q2.with).collect(); q2.recursive |= i.recursive }
                self.looked_at.clear();
                let s = self.select(&q2, frame)?;
                stream = t.triggers.is_empty() && t.view.is_none() && !t.auto && !self.looked_at.contains(&(t.db, t.root));
                let want = if i.cols.is_empty() { open.len() } else { i.cols.len() };
                if s.names.len() != want { return fail(if i.cols.is_empty() { format!("table {} has {want} columns but {} values were supplied", t.name, s.names.len()) } else { format!("{} values for {want} columns", s.names.len()) }) }
                Some(s)
            }
        };
        let excluded = self.take(t.cols.len() + 1);
        let mut upserts = vec![];
        for u in &i.upserts {
            let (mut on, any) = (None, u.on.is_empty());
            if !any {
                let names: Vec<Option<usize>> = u.on.iter().map(|x| { let mut e = &x.e; while let Ex::Collate(y, _) = &e.k { e = y } match &e.k { Ex::Id(n, _) if n.len() == 1 => t.col(&n[0]).or_else(|| (same(&n[0], "rowid") && t.clustered.is_none()).then_some(t.cols.len())), _ => None } }).collect();
                let is = |cols: Vec<usize>| cols.len() == names.len() && cols.iter().all(|c| names.contains(&Some(*c)));
                if is(vec![t.cols.len()]) || t.alias.is_some_and(|a| is(vec![a])) || t.clustered.as_ref().is_some_and(|c| is(c.cols[..c.own].iter().filter_map(|k| if let Key::Col(i) = k.0 { Some(i) } else { None }).collect())) { on = Some(None) }
                else if let Some(k) = t.indexes.iter().position(|ix| ix.unique.is_some() && (ix.filter.is_none() || u.filter.is_some()) && is(ix.cols[..ix.own].iter().filter_map(|k| if let Key::Col(i) = k.0 { Some(i) } else { None }).collect())) { on = Some(Some(k)) }
                else { return fail("ON CONFLICT clause does not match any PRIMARY KEY or UNIQUE constraint") }
            }
            let set = match &u.set {
                None => None,
                Some((a, f)) => {
                    let alias = i.alias.clone().unwrap_or(t.name.clone());
                    let mut mine = table_src(&t, to.old, alias, None);
                    let mut theirs = table_src(&t, excluded, "excluded".into(), None);
                    for c in theirs.cols.iter_mut() { c.hide = true }
                    theirs.rowid = false;
                    mine.rowid = true;
                    let s = Scope { srcs: vec![mine, theirs], up: frame, ..Scope::default() };
                    Some((self.assigns(a, &t, &s)?, f.as_ref().map(|f| self.x(f, &s)).transpose()?))
                }
            };
            upserts.push(UpsertPlan { on, any, set });
        }
        let ret = self.ret(&i.ret, &t, to.new, i.alias.as_ref(), frame)?;
        let t = &to.t;
        let direct = to.open && upserts.is_empty() && ret.is_none() && !t.auto && !t.strict && t.triggers.is_empty() && to.made.is_empty() && !t.generated() && to.checks.is_empty() && rowid.is_none() && places.iter().all(|p| p.is_some())
            && to.new_keys.iter().all(|k| k.filter.is_none() && k.cols.iter().all(|x| matches!(x, X::Reg(_))));
        Ok(InsertPlan { to, or: i.or, from, places, rowid, upserts, excluded, ret, stream, direct })
    }
    fn assigns(&mut self, a: &[Assign], t: &Table, s: &Scope) -> Res<Vec<(usize, X)>> {
        let mut out: Vec<(usize, X)> = vec![];
        for (names, e) in a {
            let vals: Vec<X> = if names.len() == 1 { vec![self.x(e, s)?] } else {
                match &e.k {
                    Ex::Row(v) if v.len() == names.len() => v.iter().map(|e| self.x(e, s)).collect::<Res<_>>()?,
                    Ex::Sub(q) => { let q = self.sub(q, s)?; if q.sel.names.len() != names.len() { return fail(format!("{} columns assigned {} values", names.len(), q.sel.names.len())) } (0..names.len()).map(|i| X::Sub(q.clone(), i)).collect() }
                    Ex::Row(v) => return fail(format!("{} columns assigned {} values", names.len(), v.len())),
                    _ => return fail(format!("{} columns assigned 1 values", names.len())),
                }
            };
            for (n, x) in names.iter().zip(vals) {
                let c = match t.col(n) { Some(c) => c, None if ["rowid", "oid", "_rowid_"].iter().any(|w| same(w, n)) && t.clustered.is_none() => t.cols.len(), None => return fail(format!("no such column: {n}")) };
                if c < t.cols.len() && t.cols[c].gen.is_some() { return fail(format!("cannot UPDATE generated column \"{}\"", t.cols[c].name)) }
                // the last one wins
                out.retain(|o| o.0 != c);
                out.push((c, x));
            }
        }
        Ok(out)
    }
    #[allow(clippy::too_many_arguments)]
    fn changes(&mut self, t: Rc<Table>, alias: Option<&String>, with: &[Cte], recursive: bool, from: Option<&From>, filter: Option<&Expr>, set: Option<&[Assign]>, order: &[Term], limit: Option<&Expr>, offset: Option<&Expr>, ret: &[Out], or: Option<Conflict>, hint: &Hint, frame: Option<&Scope>) -> Res<ChangePlan> {
        let mut to = self.target(&t)?;
        let shown = alias.cloned().unwrap_or(t.name.clone());
        // find the rows with a query over the table, and the other sources if there are any
        let me = From::Table { db: Some(self.c.dbs[t.db].name.clone()), name: t.name.clone(), args: None, alias: Some(shown.clone()), hint: hint.clone() };
        let from = match from { Some(f) => From::Join(Box::new(me), Box::new(f.clone()), Join::Inner, On::None), None => me };
        let many = matches!(from, From::Join(..));
        let id = |n: &str| Expr { k: Ex::Id(vec![shown.clone(), n.into()], false), at: (0, 0) };
        let mut cols: Vec<Out> = vec![];
        if t.view.is_some() { for c in &t.cols { cols.push(Out::Expr(id(&c.name), None)) } } else { match &t.clustered { Some(c) => for (k, _) in &c.cols { if let Key::Col(i) = k { cols.push(Out::Expr(id(&t.cols[*i].name), None)) } }, None => cols.push(Out::Expr(id("rowid"), None)) } }
        let width = cols.len();
        // values that other sources give are worked out on the spot
        let early = many || t.view.is_some();
        let mut targets = vec![];
        if let (Some(a), true) = (set, early) {
            for (names, e) in a { for (k, n) in names.iter().enumerate() {
                let c = match t.col(n) { Some(c) => c, None if same(n, "rowid") => t.cols.len(), None => return fail(format!("no such column: {n}")) };
                let e = if names.len() == 1 { e.clone() } else { match &e.k { Ex::Row(v) if v.len() == names.len() => v[k].clone(), _ => return fail("this form of SET with FROM is not supported yet") } };
                targets.push(c);
                cols.push(Out::Expr(e, None));
            } }
        }
        let q = Select { with: with.to_vec(), recursive, first: Core::Query(Box::new(Query { distinct: false, cols, from: Some(from), filter: filter.cloned(), group: vec![], having: None, windows: vec![] })), rest: vec![], order: order.to_vec(), limit: limit.cloned(), offset: offset.cloned() };
        self.finds = true;
        let sel = self.select(&q, frame)?;
        let Body::Core(source) = sel.body else { return fail("a change needs a table") };
        let set = match set { None => None, Some(_) if early => Some(targets.iter().enumerate().map(|(i, c)| (*c, X::Lit(Int((width + i) as i64)))).collect()), Some(a) => { let s = Scope { srcs: vec![table_src(&t, to.old, shown.clone(), Some(self.c.dbs[t.db].name.clone()))], up: frame, ..Scope::default() }; Some(self.assigns(a, &t, &s)?) } };
        let ret = self.ret(ret, &t, if set.is_some() { to.new } else { to.old }, alias, frame)?;
        to.whole.fill_slots();
        let lean = if early || ret.is_some() || sel.order.len() + sel.limit.iter().len() + sel.offset.iter().len() > 0 && false { None } else { self.lean(&to, &source, set.as_deref(), or, sel.order.is_empty() && sel.limit.is_none() && sel.offset.is_none()) };
        Ok(ChangePlan { lean, to, or, source: *source, order: sel.order, limit: sel.limit, offset: sel.offset, set, early, ret, width })
    }
    fn lean(&self, to: &Target, c: &Core_, set: Option<&[(usize, X)]>, or: Option<Conflict>, all: bool) -> Option<Lean> {
        let t = &to.t;
        let n = t.cols.len();
        if t.clustered.is_some() || t.view.is_some() || !t.triggers.is_empty() || t.generated() || !matches!(or, None | Some(Conflict::Abort)) { return None }
        let cols: Vec<usize> = set.iter().flat_map(|s| s.iter().map(|s| s.0)).collect();
        if cols.iter().any(|c| *c == n || Some(*c) == t.alias || t.cols[*c].not_null.is_some_and(|h| h != Conflict::Abort)) { return None }
        let touch: Vec<usize> = (0..t.indexes.len()).filter(|i| { let ix = &t.indexes[*i]; set.is_none() || ix.filter.is_some() || ix.cols.iter().any(|(k, _)| match k { Key::Col(c) => cols.contains(c), Key::Expr(_) => true, Key::Rowid => false }) }).collect();
        if set.is_some() && touch.iter().any(|i| t.indexes[*i].unique.is_some()) { return None }
        let mut need = vec![false; n + 1];
        {
            let mut look = |x: &X| super::plan::reads(x, &mut |r| for b in [to.old, to.new] { if (b..=b + n).contains(&r) { need[r - b] = true } });
            for i in &touch { for k in [&to.old_keys[*i], &to.new_keys[*i]] { k.cols.iter().chain(&k.filter).for_each(&mut look) } }
            if let Some(s) = set { s.iter().for_each(|s| look(&s.1)); to.checks.iter().for_each(|c| look(&c.1)) }
        }
        let tame = |x: &X| super::plan::simple(x);
        let level = match &c.levels[..] { [l] => l, _ => return None };
        let stream = all && !c.distinct && set.iter().all(|s| s.iter().all(|s| tame(&s.1))) && level.on.iter().chain(&level.tests).chain(&c.pre).all(tame) && matches!(level.access, Access::Scan(false) | Access::RowidRange(_, _, false) | Access::Rowid(_));
        Some(Lean {
            need: t.stored.iter().map(|c| if need[*c] && Some(*c) != t.alias { (*c, t.cols[*c].aff == Aff::Real) } else { (usize::MAX, false) }).collect(),
            put: t.stored.iter().map(|c| cols.contains(c).then_some(*c)).collect(),
            free: self.c.pointing(t).is_empty() && t.fks.iter().all(|f| set.is_none() || f.cols.iter().all(|c| !cols.contains(c))),
            rules: t.strict || !to.checks.is_empty() || cols.iter().any(|c| t.cols[*c].not_null.is_some()),
            cols, touch, stream,
        })
    }
    pub fn update(&mut self, u: &Update, frame: Option<&Scope>) -> Res<ChangePlan> { let t = self.writable(u.db.as_deref(), &u.table, 1)?; self.changes(t, u.alias.as_ref(), &u.with, u.recursive, u.from.as_ref(), u.filter.as_ref(), Some(&u.set), &u.order, u.limit.as_ref(), u.offset.as_ref(), &u.ret, u.or, &u.hint, frame) }
    pub fn delete(&mut self, d: &Delete, frame: Option<&Scope>) -> Res<ChangePlan> { let t = self.writable(d.db.as_deref(), &d.table, 2)?; self.changes(t, d.alias.as_ref(), &d.with, d.recursive, None, d.filter.as_ref(), None, &d.order, d.limit.as_ref(), d.offset.as_ref(), &d.ret, None, &d.hint, frame) }
}

/// What becomes of a row: nothing, another record, or nothing is left.
enum Act { Keep, Put, Drop, /** the same with other numbers in `poke` */ Poke }
/// An INSERT on its way.
struct Adding { done: i64, given: Vec<Vec<Cell>>, /** a missing parent has to be found before the row goes in, as there is no way back */ early: bool, keys: Vec<Cell> }
/// What became of a row that was to be added.
enum Added { Yes, Skipped }

/// Do all its foreign keys refer to row ids?
fn to_elders(to: &Target) -> bool { to.elders.iter().all(|e| e.is_some()) }

impl Run<'_> {
    // ---- storage, with a way back ----

    fn key(&mut self, t: &Table, ix: &Index, k: Vec<Cell>, add: bool) -> Res<bool> {
        let f = &mut self.c.dbs[t.db].file;
        if add { f.insert_key(ix.root, &k, &ix.parts) } else { f.delete_key(ix.root, &k, &ix.parts) }.map_err(Into::into)
    }
    fn keys(&mut self, k: &Keys) -> Res<Option<Vec<Cell>>> { if let Some(f) = &k.filter { if !self.holds(f)? { return Ok(None) } } k.cols.iter().map(|x| self.eval(x)).collect::<Res<_>>().map(Some) }
    /// The same into `v`. `false`: no entry.
    fn keys_into(&mut self, k: &Keys, v: &mut Vec<Cell>) -> Res<bool> { v.clear(); if let Some(f) = &k.filter { if !self.holds(f)? { return Ok(false) } } for x in &k.cols { let c = match x { X::Reg(r) => self.regs[*r].clone(), x => self.eval(x)? }; v.push(c) } Ok(true) }
    fn record(&self, to: &Target, base: usize) -> Vec<Cell> { to.t.stored.iter().map(|c| if Some(*c) == to.t.alias { Null } else { self.regs[base + c].clone() }).collect() }
    /// Brings a whole row into `old`.
    fn load(&mut self, to: &Target, id: &Id) -> Res<bool> {
        match id {
            Id::Row(i) => Ok(self.fetch(&to.whole, &to.whole.slots, &to.t, *i, &[])? == Some(true)),
            Id::Key(k) => {
                let c = to.t.clustered.clone().expect("a key");
                let mut at = Cursor::new();
                let f = &mut self.c.dbs[to.t.db].file;
                at.seek_key(f, to.t.root, k, &c.parts, false)?;
                if !at.valid() { return Ok(false) }
                let Some(v) = at.with(f, |d| if compare_start(d, k, &c.parts)?.is_eq() { decode(d).map(Some) } else { Ok(None) })? else { return Ok(false) };
                for (i, c) in to.t.stored.iter().enumerate() { let v = match v.get(i) { Some(v) => v.clone(), None => match &to.defaults[*c] { Some(x) => { let v = self.eval(x)?; apply(v, to.t.cols[*c].aff) } None => Null } }; self.regs[to.old + c] = if to.t.cols[*c].aff == Aff::Real { if let Int(i) = v { Real(i as f64) } else { v } } else { v } }
                for (c, x) in &to.whole.made { let v = self.eval(x)?; self.regs[to.old + c] = v }
                Ok(true)
            }
        }
    }
    fn id_of(&self, to: &Target, base: usize) -> Id { match &to.t.clustered { None => Id::Row(to_int(&self.regs[base + to.t.cols.len()])), Some(c) => Id::Key(c.cols[..c.own].iter().filter_map(|k| if let Key::Col(i) = k.0 { Some(self.regs[base + i].clone()) } else { None }).collect()) } }
    /// Removes the row in `old` and its index entries.
    fn remove(&mut self, to: &Target, id: &Id) -> Res<()> {
        self.c.loose |= !self.c.careful;
        for (ix, k) in to.t.indexes.iter().zip(&to.old_keys) { if let Some(k) = self.keys(k)? { self.key(&to.t, ix, k, false)?; } }
        match id {
            Id::Row(i) => { self.c.dbs[to.t.db].file.delete(to.t.root, *i)?; }
            Id::Key(_) => { let c = to.t.clustered.clone().expect("a key"); let r = self.record(to, to.old); self.key(&to.t, &c, r, false)?; }
        }
        Ok(())
    }
    /// Deletes the row in `old` with all that follows from it. `false` if a trigger said to leave it.
    fn delete_row(&mut self, to: &Target, id: &Id, triggers: bool) -> Res<bool> {
        if triggers { if !self.fire(to, Time::Before, 2, &[])? { return Ok(false) } if !to.t.triggers.is_empty() && !self.load(to, id)? { return Ok(false) } }
        self.remove(to, id)?;
        self.parents(to, false)?;
        if triggers { self.fire(to, Time::After, 2, &[])?; }
        Ok(true)
    }

    // ---- constraints ----

    /// Types, NOT NULL and CHECK for the row in `new`. `false`: leave the row out.
    fn check(&mut self, to: &Target, or: Option<Conflict>, only: Option<&[usize]>) -> Res<bool> {
        let t = &to.t;
        let mut fresh = false;
        for (i, c) in t.cols.iter().enumerate() {
            if only.is_some_and(|o| !o.contains(&i)) { continue }
            let v = &self.regs[to.new + i];
            if matches!(v, Null) && Some(i) != t.alias {
                let Some(own) = c.not_null else { continue };
                let mut how = or.unwrap_or(own);
                if how == Conflict::Replace { match &to.defaults[i] { Some(x) => { let v = self.eval(x)?; let v = apply(v, c.aff); if !matches!(v, Null) { self.regs[to.new + i] = v; fresh = true; continue } how = Conflict::Abort } None => how = Conflict::Abort } }
                if how == Conflict::Ignore { return Ok(false) }
                return Err(constraint(1299, format!("NOT NULL constraint failed: {}.{}", t.name, c.name), how));
            }
            if t.strict && !matches!(v, Null) {
                let u = c.ty.to_ascii_uppercase();
                let ok = match &u[..] { "ANY" => true, "INT" | "INTEGER" => matches!(v, Int(_)), "REAL" => matches!(v, Real(_)), "TEXT" => matches!(v, Text(_)), _ => matches!(v, Blob(_)) };
                if !ok { let k = match v { Int(_) => "INT", Real(_) => "REAL", Text(_) => "TEXT", _ => "BLOB" }; return Err(constraint(3091, format!("cannot store {k} value in {u} column {}.{}", t.name, c.name), or.filter(|o| *o != Conflict::Ignore && *o != Conflict::Replace).unwrap_or(Conflict::Abort))) }
            }
        }
        if self.c.no_check { return Ok(true) }
        if fresh { self.make(to)? }
        for (n, x) in &to.checks {
            if truth(&self.eval(x)?) == Some(false) {
                let how = or.filter(|o| *o != Conflict::Replace).unwrap_or(Conflict::Abort);
                if how == Conflict::Ignore { return Ok(false) }
                return Err(constraint(275, format!("CHECK constraint failed: {n}"), how));
            }
        }
        Ok(true)
    }
    fn make(&mut self, to: &Target) -> Res<()> { for (c, x) in &to.made { let v = self.eval(x)?; self.regs[to.new + c] = v } Ok(()) }
    /// The row that has this key in a unique index.
    fn twin(&mut self, t: &Table, ix: &Index, k: &[Cell]) -> Res<Option<Id>> {
        let own = &k[..ix.own];
        if own.iter().any(|c| matches!(c, Null)) { return Ok(None) }
        let mut at = Cursor::new();
        let f = &mut self.c.dbs[t.db].file;
        at.seek_key(f, ix.root, own, &ix.parts, false)?;
        if !at.valid() { return Ok(None) }
        let Some(v) = at.with(f, |d| if compare_start(d, own, &ix.parts)?.is_eq() { decode(d).map(Some) } else { Ok(None) })? else { return Ok(None) };
        Ok(Some(match &t.clustered {
            None => Id::Row(v.last().map_or(0, to_int)),
            Some(c) => Id::Key(c.cols[..c.own].iter().map(|(k, _)| { let at = ix.cols.iter().position(|(q, _)| matches!((k, q), (Key::Col(x), Key::Col(y)) if x == y)); at.and_then(|i| v.get(i).cloned()).unwrap_or(Null) }).collect()),
        }))
    }
    fn unique_error(t: &Table, ix: Option<&Index>, how: Conflict) -> Err {
        match ix {
            None => { let c = t.alias.map_or("rowid".into(), |a| t.cols[a].name.clone()); constraint(if t.alias.is_some() { 1555 } else { 2579 }, format!("UNIQUE constraint failed: {}.{c}", t.name), how) }
            Some(ix) => { let m = if ix.cols[..ix.own].iter().any(|k| matches!(k.0, Key::Expr(_))) { format!("index '{}'", ix.name) } else { ix.cols[..ix.own].iter().filter_map(|k| if let Key::Col(i) = k.0 { Some(format!("{}.{}", t.name, t.cols[i].name)) } else { None }).collect::<Vec<_>>().join(", ") }; constraint(if ix.origin == "pk" { 1555 } else { 2067 }, format!("UNIQUE constraint failed: {m}"), how) }
        }
    }
    /// Writes the row in `new`, dealing with rows that are in the way. `mine` is the row that it
    /// replaces in an UPDATE, which is still there.
    #[allow(clippy::too_many_arguments)]
    fn store(&mut self, to: &Target, or: Option<Conflict>, mine: Option<&Id>, upserts: &[UpsertPlan], excluded: usize, hit: &mut Option<(usize, Id)>) -> Res<Added> {
        let t = &to.t;
        let same_id = |a: &Id, b: &Id| match (a, b) { (Id::Row(x), Id::Row(y)) => x == y, (Id::Key(x), Id::Key(y)) => t.clustered.as_ref().is_some_and(|c| crate::sqlite::compare_keys(x, y, &c.parts).is_eq()), _ => false };
        let id = self.id_of(to, to.new);
        let mut keys = vec![];
        for k in &to.new_keys { keys.push(self.keys(k)?) }
        // rows in the way: first those that stop this one, then those it replaces
        let mut victims: Vec<Id> = vec![];
        let moved = mine.is_none_or(|m| !same_id(m, &id));
        let mut clash = |run: &mut Self, ix: Option<usize>, twin: Id| -> Res<Option<Added>> {
            if mine.is_some_and(|m| same_id(m, &twin)) { return Ok(None) }
            if let Some(u) = upserts.iter().position(|u| u.any || u.on == Some(ix)) { let _ = excluded; *hit = Some((u, twin)); return Ok(Some(Added::Skipped)) }
            let own = match ix { None => t.clustered.as_ref().and_then(|c| c.unique).unwrap_or(t.pk_conflict), Some(i) => t.indexes[i].unique.expect("unique") };
            let _ = run;
            match or.unwrap_or(own) { Conflict::Ignore => Ok(Some(Added::Skipped)), Conflict::Replace => { if !victims.iter().any(|v| same_id(v, &twin)) { victims.push(twin) } Ok(None) } how => Err(Self::unique_error(t, match ix { Some(i) => Some(&t.indexes[i]), None => t.clustered.as_deref() }, how)) }
        };
        // what ON CONFLICT names comes first, then the newest index, and last those that replace
        let mut order: Vec<Option<usize>> = upserts.iter().filter_map(|u| u.on).collect();
        let replaces = |i: &usize| t.indexes[*i].unique == Some(Conflict::Replace);
        let list: Vec<Option<usize>> = (0..t.indexes.len()).rev().filter(|i| !replaces(i)).chain((0..t.indexes.len()).filter(replaces)).map(Some).collect();
        // the primary key of a table without row ids is one of the indexes, made in its turn
        let nth = |n: &str| n.rsplit('_').next().and_then(|n| n.parse::<usize>().ok());
        let turn = match &t.clustered { None => 0, Some(c) => list.iter().position(|i| { let x = &t.indexes[i.expect("an index")]; x.origin != "c" && nth(&x.name) < nth(&c.name) || replaces(&i.expect("an index")) }).unwrap_or(list.len()) };
        order.extend(&list[..turn]);
        order.push(None);
        order.extend(&list[turn..]);
        for (n, w) in order.iter().enumerate() {
            if order[..n].contains(w) { continue }
            let twin = match w {
                None => { if !moved { continue } match &id { Id::Row(i) => self.c.dbs[t.db].file.has(t.root, *i)?, Id::Key(k) => { let c = t.clustered.clone().expect("a key"); self.twin(t, &c, k)?.is_some() } }.then(|| id.clone()) }
                Some(i) => match (t.indexes[*i].unique, &keys[*i]) { (Some(_), Some(k)) => self.twin(t, &t.indexes[*i], k)?, _ => None },
            };
            if let Some(x) = twin { if let Some(a) = clash(self, *w, x)? { return Ok(a) } }
        }
        self.c.loose |= !self.c.careful;
        let keep = if victims.is_empty() && mine.is_none() { None } else { Some(self.regs[to.old..to.old + t.cols.len() + 1].to_vec()) };
        for v in &victims { if self.load(to, v)? { let (fire, or) = (self.c.recursive, self.or.replace(Conflict::Replace)); let ok = self.delete_row(to, v, fire)?; self.or = or; if !ok { return Ok(Added::Skipped) } } }
        if let (Some(k), false) = (&keep, victims.is_empty()) { self.regs[to.old..to.old + t.cols.len() + 1].clone_from_slice(k) }
        // for an UPDATE, only the index entries that differ are touched
        let mut kept = vec![false; keys.len()];
        if let Some(m) = mine {
            for (i, ix) in t.indexes.iter().enumerate() {
                let old = self.keys(&to.old_keys[i])?;
                if old.is_some() && old == keys[i] { kept[i] = true; continue }
                if let Some(k) = old { self.key(t, ix, k, false)?; }
            }
            if moved || t.clustered.is_some() { match m { Id::Row(i) => { self.c.dbs[t.db].file.delete(t.root, *i)?; } Id::Key(_) => { let c = t.clustered.clone().expect("a key"); let r = self.record(to, to.old); self.key(t, &c, r, false)?; } } }
        }
        let rec = self.record(to, to.new);
        match &id {
            Id::Row(i) => { let f = &mut self.c.dbs[t.db].file; let b = encode(&rec, f.old_records()); f.insert(t.root, *i, &b)? }
            Id::Key(_) => { let c = t.clustered.clone().expect("a key"); self.key(t, &c, rec, true)?; }
        }
        self.wrote(t);
        for (i, k) in keys.into_iter().enumerate() { if let (Some(k), false) = (k, kept[i]) { self.key(t, &t.indexes[i].clone(), k, true)?; } }
        Ok(Added::Yes)
    }

    // ---- statements ----

    fn give(&mut self, ret: &Option<Ret>, sink: Sink) -> Res<()> { if let Some(r) = ret { let v = r.out.iter().map(|x| self.eval(x)).collect::<Res<Vec<_>>>()?; sink(self, &v)?; } Ok(()) }
    fn count(&mut self, n: &mut i64) { *n += 1; self.counted = *n }
    fn next_rowid(&mut self, t: &Table) -> Res<i64> {
        let last = self.c.dbs[t.db].file.last_rowid(t.root)?;
        if t.auto {
            let seq = self.sequence(t)?.map_or(0, |s| s.1);
            let m = last.unwrap_or(0).max(seq);
            return if m == i64::MAX { Err(Fault { code: 13, message: "database or disk is full".into(), how: None }.into()) } else { Ok(m + 1) };
        }
        match last { None => Ok(1), Some(i64::MAX) => { for _ in 0..100 { let i = self.c.world.random() & (i64::MAX >> 1); if i > 0 && !self.c.dbs[t.db].file.has(t.root, i)? { return Ok(i) } } Err(Fault { code: 13, message: "database or disk is full".into(), how: None }.into()) } Some(i) => Ok(i + 1) }
    }
    /// The row of sqlite_sequence for a table, and its number.
    fn sequence(&mut self, t: &Table) -> Res<Option<(i64, i64)>> {
        let Some(s) = self.c.dbs[t.db].schema.tables.get("sqlite_sequence").cloned() else { return Ok(None) };
        let mut r = None;
        let name = t.name.as_bytes().to_vec();
        self.c.dbs[t.db].file.scan(s.root, &mut |id, b| { let v = decode(b)?; if matches!(v.first(), Some(Text(n)) if n[..] == name[..]) { r = Some((id, v.get(1).map_or(0, to_int))); return Ok(false) } Ok(true) })?;
        Ok(r)
    }
    pub fn insert(&mut self, p: &InsertPlan, sink: Sink) -> Res<i64> {
        self.or = p.or;
        let mut st = Adding { done: 0, given: vec![], early: !self.c.careful, keys: std::mem::take(&mut self.b.keys) };
        match &p.from {
            Some(s) if p.stream => self.select(s, &mut |run, r| run.insert_row(p, r, &mut st).map(|_| true))?,
            // all rows first: the source may read the table that is being changed
            Some(s) => { let mut rows: Vec<super::Row> = vec![]; self.select(s, &mut |_, r| { rows.push(r.into()); Ok(true) })?; for r in rows { self.insert_row(p, &r, &mut st)? } }
            None => self.insert_row(p, &[], &mut st)?,
        }
        self.b.keys = st.keys;
        for g in st.given { sink(self, &g)?; }
        Ok(st.done)
    }
    /// Adds a row whose values can go in as they are. `false`: it needs the long way.
    fn insert_direct(&mut self, p: &InsertPlan, r: &[Cell], st: &mut Adding) -> Res<bool> {
        let to = &p.to;
        let t = &*to.t;
        let value = |c: usize| &r[p.places[c].expect("checked")];
        for (i, c) in t.cols.iter().enumerate() {
            let fits = match (value(i), c.aff) { (Null, _) => c.not_null.is_none() && Some(i) != t.alias, (Int(_), a) => !matches!(a, Aff::Text | Aff::Real), (Text(_), a) => matches!(a, Aff::Text | Aff::Blob), (Real(_), a) => matches!(a, Aff::Real | Aff::Blob), (Blob(_), _) => true };
            if !fits { return Ok(false) }
        }
        let id = match t.alias { Some(a) => match value(a) { Int(i) => *i, _ => return Ok(false) }, None => self.next_rowid(t)? };
        let f = &mut self.c.dbs[t.db].file;
        // a missing parent takes more than this
        if self.c.foreign_keys { for (k, root) in t.fks.iter().zip(&to.elders) { match value(k.cols[0]) { Null => {} Int(i) => if !f.has(root.expect("checked"), *i)? { return Ok(false) }, _ => return Ok(false) } } }
        let rec = &mut self.b.rec;
        rec.clear();
        encode_into(t.stored.iter().map(|c| if Some(*c) == t.alias { &Null } else { value(*c) }), f.old_records(), rec);
        let new = f.insert_new(t.root, id, rec);
        self.c.loose |= st.early && !matches!(new, Ok(false));
        if !new? { return Ok(false) }
        if !t.indexes.is_empty() {
            let keys = &mut st.keys;
            keys.clear();
            for k in &to.new_keys { for x in &k.cols { let X::Reg(r) = x else { unreachable!() }; let c = r - to.new; keys.push(if c == t.cols.len() { Int(id) } else { value(c).clone() }) } }
            let (mut rest, mut what) = (&keys[..], [(0, &[][..], &[][..]); 8]);
            for (many, ks) in t.indexes.chunks(8).zip(to.new_keys.chunks(8)) {
                for ((ix, k), w) in many.iter().zip(ks).zip(&mut what) { let (a, b) = rest.split_at(k.cols.len()); *w = (ix.root, a, &ix.parts); rest = b }
                self.c.dbs[t.db].file.insert_keys(&what[..many.len()])?;
            }
        }
        self.c.world.last = id;
        self.count(&mut st.done);
        Ok(true)
    }
    fn insert_row(&mut self, p: &InsertPlan, r: &[Cell], st: &mut Adding) -> Res<()> {
        if p.direct && (!self.c.foreign_keys || to_elders(&p.to)) && self.insert_direct(p, r, st)? { return Ok(()) }
        let to = &p.to;
        let t = &*to.t;
        let n = t.cols.len();
        let fires = !t.triggers.is_empty();
        for (i, c) in t.cols.iter().enumerate() {
            let v = match p.places[i] { Some(k) => r[k].clone(), None => match &to.defaults[i] { Some(x) if c.gen.is_none() => self.eval(x)?, _ => Null } };
            self.regs[to.new + i] = apply(v, c.aff);
        }
        let mut id = match (p.rowid, t.alias) { (Some(k), _) => r[k].clone(), (_, Some(a)) => self.regs[to.new + a].clone(), _ => Null };
        if t.clustered.is_none() && t.view.is_none() && !matches!(id, Null | Int(_)) { match as_rowid(&id) { Some(i) => id = Int(i), None => return Err(Fault { code: 20, message: "datatype mismatch".into(), how: None }.into()) } }
        if fires {
            self.regs[to.new + n] = if matches!(id, Null) { Int(-1) } else { id.clone() };
            if let (Some(a), true) = (t.alias, matches!(id, Null)) { self.regs[to.new + a] = Int(-1) }
            self.make(to)?;
            if t.view.is_some() { self.fire(to, Time::Instead, 0, &[])?; return Ok(()) }
            if !self.fire(to, Time::Before, 0, &[])? { return Ok(()) }
        }
        let known = !matches!(id, Null);
        if t.clustered.is_none() {
            if !known { id = Int(self.next_rowid(t)?) }
            self.regs[to.new + n] = id.clone();
            if let Some(a) = t.alias { self.regs[to.new + a] = id.clone() }
        }
        if !to.made.is_empty() { self.make(to)? }
        if !self.check(to, p.or, None)? { return Ok(()) }
        if st.early { self.orphan(to)? }
        // nothing but the row id can stand in its way
        if let (true, Int(i)) = (to.open && p.upserts.is_empty(), &id) {
            let f = &mut self.c.dbs[t.db].file;
            let mut rec = std::mem::take(&mut self.b.rec);
            rec.clear();
            encode_into(t.stored.iter().map(|c| if Some(*c) == t.alias { &Null } else { &self.regs[to.new + c] }), f.old_records(), &mut rec);
            let new = f.insert_new(t.root, *i, &rec);
            self.b.rec = rec;
            self.c.loose |= st.early && new.is_err();
            let new = new?;
            if new {
            self.c.loose |= st.early;
            for (ix, k) in t.indexes.iter().zip(&to.new_keys) { if self.keys_into(k, &mut st.keys)? { self.c.dbs[t.db].file.insert_key(ix.root, &st.keys, &ix.parts)?; } }
            return self.inserted(p, id, fires, st);
            }
        }
        let mut hit = None;
        match self.store(to, p.or, None, &p.upserts, p.excluded, &mut hit)? {
            Added::Yes => {}
            Added::Skipped => {
                let Some((u, twin)) = hit else { return Ok(()) };
                let Some((set, filter)) = &p.upserts[u].set else { return Ok(()) };
                for i in 0..=n { self.regs[p.excluded + i] = self.regs[to.new + i].clone() }
                if !self.load(to, &twin)? { return Ok(()) }
                if let Some(f) = filter { if !self.holds(f)? { return Ok(()) } }
                let or = self.or.replace(Conflict::Abort);
                let ok = self.update_row(to, &twin, set, None, None)?;
                self.or = or;
                if !ok { return Ok(()) }
                self.count(&mut st.done);
                if let Some(r) = &p.ret { st.given.push(r.out.iter().map(|x| self.eval(x)).collect::<Res<_>>()?) }
                return Ok(());
            }
        }
        self.inserted(p, id, fires, st)
    }
    fn inserted(&mut self, p: &InsertPlan, id: Cell, fires: bool, st: &mut Adding) -> Res<()> {
        let to = &p.to;
        if let (Int(i), None) = (&id, &to.t.clustered) { self.c.world.last = *i }
        if to.t.auto { if let Int(i) = id { self.bump(&to.t, i)? } }
        self.count(&mut st.done);
        if !st.early { self.children(to)? }
        if let Some(r) = &p.ret { st.given.push(r.out.iter().map(|x| self.eval(x)).collect::<Res<_>>()?) }
        if fires { self.fire(to, Time::After, 0, &[])?; }
        Ok(())
    }
    fn lean_one(&mut self, p: &ChangePlan, l: &Lean, id: i64, done: &mut i64) -> Res<()> {
        let to = &p.to;
        let ok = match self.lean_row(p, l, id)? { Some(y) => y, None => self.load(to, &Id::Row(id))? && match &p.set { Some(s) => self.update_row(to, &Id::Row(id), s, None, p.or)?, None => self.delete_row(to, &Id::Row(id), true)? } };
        if ok { self.count(done) }
        Ok(())
    }
    /// Changes or removes one row as `Lean` says. `None`: this row needs the long way.
    fn lean_row(&mut self, p: &ChangePlan, l: &Lean, id: i64) -> Res<Option<bool>> {
        let t = &*p.to.t;
        let (mut rec, mut out) = (std::mem::take(&mut self.b.rec), std::mem::take(&mut self.b.out));
        let Some(at) = self.c.dbs[t.db].file.find(t.root, id, &mut rec)? else { self.b.rec = rec; self.b.out = out; return Ok(Some(false)) };
        let r = self.work_out(p, l, id, &rec, &mut out);
        let file = &mut self.c.dbs[t.db].file;
        let r = r.and_then(|r| Ok(Some(match r {
            None => return Ok(None),
            Some(Act::Keep) => false,
            Some(Act::Put) => { file.put_at(&at, &out)?; true }
            Some(Act::Poke) => { file.poke_at(&at, self.b.poke.iter().map(|(at, b, n)| (*at, &b[..*n])), &mut rec)?; true }
            Some(Act::Drop) => { file.drop_at(&at)?; true }
        })));
        (self.b.rec, self.b.out) = (rec, out);
        r
    }
    /// What becomes of a row's record. A new one is left in `out`. The indexes are changed here.
    #[inline]
    fn work_out(&mut self, p: &ChangePlan, l: &Lean, id: i64, rec: &[u8], out: &mut Vec<u8>) -> Res<Option<Act>> {
        let to = &p.to;
        let t = &*to.t;
        let n = t.stored.len();
        // with no index to change, a row that goes needs no look
        if p.set.is_none() && l.touch.is_empty() { self.c.loose |= !self.c.careful; return Ok(Some(Act::Drop)) }
        if self.b.lay2.len() < n { self.b.lay2.resize(n, (0, 0)) }
        if crate::sqlite::layout(rec, &mut self.b.lay2[..n])? < n { return Ok(None) }
        Self::unpack(&mut self.regs[to.old..], &l.need, rec, &self.b.lay2[..n]);
        for r in std::iter::once(t.cols.len()).chain(t.alias) { self.regs[to.old + r] = Int(id); self.regs[to.new + r] = Int(id) }
        // one column that gets another whole number of the same size
        if let (Some([(c, x)]), true) = (p.set.as_deref(), l.touch.is_empty() && to.checks.is_empty() && !t.strict && !matches!(t.cols.get(p.set.as_ref().map_or(0, |s| s[0].0)).map(|c| c.aff), None | Some(Aff::Text | Aff::Real))) {
            if let Some(v) = self.whole(x) {
                let k = l.put.iter().position(|p| *p == Some(*c)).expect("it is set");
                let at = self.b.lay2[k];
                if let Some((b, w)) = crate::sqlite::same_room(&Int(v), at.0, self.c.dbs[t.db].file.old_records()) {
                    self.c.loose |= !self.c.careful;
                    self.b.poke.clear();
                    self.b.poke.push((at.1 as usize, b, w));
                    self.wrote(t);
                    return Ok(Some(Act::Poke));
                }
            }
        }
        let Some(set) = &p.set else {
            self.c.loose |= !self.c.careful;
            if l.touch.is_empty() { return Ok(Some(Act::Drop)) }
            let mut a = std::mem::take(&mut self.b.spare.0);
            if l.touch.iter().all(|i| { let k = &to.old_keys[*i]; k.filter.is_none() && k.cols.iter().all(|x| matches!(x, X::Reg(_))) }) {
                a.clear();
                for i in &l.touch { for x in &to.old_keys[*i].cols { if let X::Reg(r) = x { a.push(self.regs[*r].clone()) } } }
                let (mut rest, mut what) = (&a[..], [(0, &[][..], &[][..]); 8]);
                for many in l.touch.chunks(8) {
                    for (i, w) in many.iter().zip(&mut what) { let (x, y) = rest.split_at(to.old_keys[*i].cols.len()); let ix = &t.indexes[*i]; *w = (ix.root, x, &ix.parts); rest = y }
                    self.c.dbs[t.db].file.delete_keys(&what[..many.len()])?;
                }
            } else { for i in &l.touch { if self.keys_into(&to.old_keys[*i], &mut a)? { let ix = &t.indexes[*i]; self.c.dbs[t.db].file.delete_key(ix.root, &a, &ix.parts)?; } } }
            self.b.spare.0 = a;
            return Ok(Some(Act::Drop));
        };
        for (c, _) in &l.need { if *c != usize::MAX { self.regs[to.new + c] = self.regs[to.old + c].clone() } }
        for (c, x) in set { let v = self.eval(x)?; self.regs[to.new + c] = apply(v, t.cols[*c].aff) }
        if l.rules && !self.check(to, p.or, Some(&l.cols))? { return Ok(Some(Act::Keep)) }
        // from here on nothing but a broken file can stop it
        self.c.loose |= !self.c.careful;
        if !l.touch.is_empty() {
            let (mut a, mut b) = std::mem::take(&mut self.b.spare);
            for i in &l.touch {
                let (x, y) = (self.keys_into(&to.old_keys[*i], &mut a)?, self.keys_into(&to.new_keys[*i], &mut b)?);
                if x == y && a == b { continue }
                let (ix, f) = (&t.indexes[*i], &mut self.c.dbs[t.db].file);
                if x && y { f.change_key(ix.root, &a, &b, &ix.parts)?; continue }
                if x { f.delete_key(ix.root, &a, &ix.parts)?; }
                if y { f.insert_key(ix.root, &b, &ix.parts)?; }
            }
            self.b.spare = (a, b);
        }
        let (regs, old) = (&self.regs, self.c.dbs[t.db].file.old_records());
        // mostly the new values fit where the old ones are
        self.b.poke.clear();
        for (at, c) in l.put.iter().enumerate().filter_map(|(i, c)| c.map(|c| (self.b.lay2[i], c))) { match crate::sqlite::same_room(&regs[to.new + c], at.0, old) { Some((b, n)) => self.b.poke.push((at.1 as usize, b, n)), None => { self.b.poke.clear(); break } } }
        if !self.b.poke.is_empty() { self.wrote(t); return Ok(Some(Act::Poke)) }
        out.clear();
        crate::sqlite::patch(rec, &self.b.lay2[..n], |i| l.put[i].map(|c| &regs[to.new + c]), old, out);
        self.wrote(t);
        Ok(Some(Act::Put))
    }
    /// The same for all rows of a table that pass, leaf by leaf.
    fn sweep(&mut self, p: &ChangePlan, l: &Lean, done: &mut i64) -> Res<()> {
        let t = p.to.t.clone();
        let lv = &p.source.levels[0];
        for x in &p.source.pre { if !self.holds(x)? { return Ok(()) } }
        let Some((lo, hi)) = self.bounds(lv)? else { return Ok(()) };
        let with = self.quick(lv)?;
        let (mut cur, mut out, mut open) = (Cursor::new(), vec![], vec![]);
        let first = lv.quick.iter().map(|q| q.at + 1).max().unwrap_or(0).max(lv.slots.len());
        let mut lay = vec![(0, 0); first];
        let bare = lv.on.is_empty() && lv.tests.is_empty();
        { let f = &mut self.c.dbs[t.db].file; match lo { Some(a) => cur.seek_row(f, t.root, a)?, None => cur.first(f, t.root)? } }
        // what can be worked out for whole pages
        let tests: Vec<&X> = lv.quick.iter().map(|q| &q.all).chain(&lv.on).chain(&lv.tests).collect();
        let one = match p.set.as_deref() { None => Some(None), Some([(c, x)]) if *c < t.cols.len() && p.to.checks.is_empty() && !t.strict && !matches!(t.cols[*c].aff, Aff::Text | Aff::Real) => Some(Some((t.stored.iter().position(|s| s == c), x))), _ => None };
        let mut sheet = match &one {
            Some(what) if l.touch.is_empty() && t.clustered.is_none() && lv.made.is_empty() => {
                // values are worked out from the row as it was, which has registers of its own
                let slots: Vec<(usize, bool)> = t.stored.iter().map(|c| (*c, false)).collect();
                let seen = Where { base: p.to.old, width: t.cols.len(), slots: &slots };
                Sheet::plan(lv.there(), &t, None, &tests).and_then(|a| match what { Some((Some(at), x)) => Some((a, Some((*at, *x, Sheet::plan(seen, &t, None, &[x])?)))), Some(_) => None, None => Some((a, None)) })
            }
            _ => None,
        };
        let (mut picked, mut values, mut rest) = (vec![], vec![], vec![]);
        while let Some((n, from)) = cur.leaf() {
            self.c.stopped()?;
            if let Some((see, set)) = &mut sheet {
                let to = match hi { Some(h) => n.upto(h)?, None => n.len() };
                let m = to.saturating_sub(from);
                if m > 3 && see.read(&n, from, to)? && see.pick(&tests, &self.binds, m, &mut picked) && match set { Some((_, x, s)) => picked.is_empty() || s.read(&n, from, to)? && s.values(x, &self.binds, m, &mut values), None => true } {
                    let last = n.id(n.len() - 1)?;
                    let f = &mut self.c.dbs[t.db].file;
                    let shape = f.shape;
                    rest.clear();
                    if !picked.is_empty() {
                        self.c.loose |= !self.c.careful;
                        let mut d = n.draft()?;
                        match set {
                            Some((at, _, _)) => d.put_ints(*at, from, &picked, &values, f.old_records(), &mut rest)?,
                            None => { let gone: Vec<usize> = picked.iter().map(|k| from + *k as usize).collect(); d.without(&gone)? }
                        }
                        // those that need another size
                        for k in &rest {
                            let i = from + *k as usize;
                            let (Some((id, rec)), Some((at, _, _))) = (n.cell(i)?, &*set) else { rest.clear(); rest.push(u32::MAX); break };
                            let lay = &mut self.b.lay2;
                            if lay.len() < t.stored.len() { lay.resize(t.stored.len(), (0, 0)) }
                            let w = crate::sqlite::layout(rec, &mut lay[..t.stored.len()])?;
                            let v = Int(values[*k as usize]);
                            out.clear();
                            crate::sqlite::patch(rec, &lay[..w], |c| (c == *at).then_some(&v), f.old_records(), &mut out);
                            if w <= *at || d.too_long(out.len()) { rest.clear(); rest.push(u32::MAX); break }
                            let _ = id;
                            d.swap(i, &out)?;
                        }
                        // something in this page is not that simple after all
                        if rest.first() != Some(&u32::MAX) { f.put_leaf(t.root, last, d)?; self.wrote(&t); self.count_many(done, picked.len() as i64) }
                    }
                    if rest.first() != Some(&u32::MAX) {
                        if to < n.len() || last == i64::MAX { break }
                        let f = &mut self.c.dbs[t.db].file;
                        if f.shape == shape { cur.next_leaf(f)? } else { cur.seek_row(f, t.root, last + 1)? }
                        continue;
                    }
                }
            }
            if !n.in_one_piece()? {
                let mut last = 0;
                for i in from..n.len() {
                    last = n.id(i)?;
                    if hi.is_some_and(|h| last > h) { return Ok(()) }
                    if self.fetch(lv, &lv.slots, &t, last, &with)? != Some(true) { continue }
                    let mut pass = true;
                    for x in lv.on.iter().chain(&lv.tests) { if pass && !self.holds(x)? { pass = false } }
                    if pass { self.lean_one(p, l, last, done)? }
                }
                if last == i64::MAX { break }
                cur.seek_row(&mut self.c.dbs[t.db].file, t.root, last + 1)?;
                continue;
            }
            let (mut new, mut gone, mut long, mut end, mut count): (Option<Node>, Vec<usize>, Vec<(i64, Vec<u8>)>, bool, i64) = (None, vec![], vec![], false, 0);
            let last = if n.len() == 0 { break } else { n.id(n.len() - 1)? };
            for i in from..n.len() {
                let Some((id, rec)) = n.cell(i)? else { return fail("a row came apart") };
                if hi.is_some_and(|h| id > h) { end = true; break }
                if first > 0 || !bare {
                    open.clear();
                    let k = crate::sqlite::layout(rec, &mut lay)?;
                    if !Self::passes(lv, &with, false, rec, &lay[..k], &mut open) { continue }
                    if !bare || !open.is_empty() {
                        Self::unpack(&mut self.regs[lv.base..], &lv.slots, rec, &lay[..k]);
                        self.complete(lv, &lv.slots, &t, k.min(lv.slots.len()), id)?;
                        let mut pass = self.settle_open(lv, &open)?;
                        for x in lv.on.iter().chain(&lv.tests) { if pass && !self.holds(x)? { pass = false } }
                        if !pass { continue }
                    }
                }
                let act = self.work_out(p, l, id, rec, &mut out)?;
                match act {
                    Some(Act::Keep) => continue,
                    Some(Act::Drop) => gone.push(i),
                    Some(Act::Poke) => { let d = match &mut new { Some(d) => d, d => d.insert(n.draft()?) }; for (at, b, k) in &self.b.poke { d.poke(i, *at, &b[..*k])? } }
                    Some(Act::Put) if !n.too_long(out.len()) => match &mut new { Some(d) => d, d => d.insert(n.draft()?) }.swap(i, &out)?,
                    Some(Act::Put) => long.push((id, out.clone())),
                    None => long.push((id, vec![])),
                }
                count += 1;
            }
            if count == 0 { if end { break } cur.next_leaf(&mut self.c.dbs[t.db].file)?; continue }
            self.count_many(done, count);
            if !gone.is_empty() && new.is_none() { new = Some(n.draft()?) }
            if let Some(d) = &mut new { d.without(&gone)? }
            let f = &mut self.c.dbs[t.db].file;
            let shape = f.shape;
            if let Some(d) = new { f.put_leaf(t.root, last, d)? }
            for (id, r) in long {
                if !r.is_empty() { self.c.dbs[t.db].file.insert(t.root, id, &r)?; continue }
                // a row from before a column was added
                let to = &p.to;
                let ok = self.load(to, &Id::Row(id))? && match &p.set { Some(s) => self.update_row(to, &Id::Row(id), s, None, p.or)?, None => self.delete_row(to, &Id::Row(id), true)? };
                if !ok { self.count_many(done, -1) }
            }
            if end || last == i64::MAX { break }
            let f = &mut self.c.dbs[t.db].file;
            if f.shape == shape { cur.next_leaf(f)? } else { cur.seek_row(f, t.root, last + 1)? }
        }
        Ok(())
    }
    fn count_many(&mut self, n: &mut i64, by: i64) { *n += by; self.counted = *n }
    fn bump(&mut self, t: &Table, i: i64) -> Res<()> {
        let Some(s) = self.c.dbs[t.db].schema.tables.get("sqlite_sequence").cloned() else { return Ok(()) };
        let old = self.sequence(t)?;
        if old.is_some_and(|o| o.1 >= i) { return Ok(()) }
        let rec = encode(&[text(&t.name), Int(i)], false);
        let id = match old { Some((id, _)) => id, None => self.c.dbs[t.db].file.last_rowid(s.root)?.map_or(1, |x| x + 1) };
        self.c.dbs[t.db].file.insert(s.root, id, &rec).map_err(Into::into)
    }
    /// Changes the row in `old`, whose id is `id`. `false` if it was left as it is.
    fn update_row(&mut self, to: &Target, id: &Id, set: &[(usize, X)], vals: Option<&[Cell]>, or: Option<Conflict>) -> Res<bool> {
        let t = to.t.clone();
        let n = t.cols.len();
        let mut new = self.regs[to.old..=to.old + n].to_vec();
        for (c, x) in set {
            let v = match vals { Some(v) => { let X::Lit(Int(i)) = x else { unreachable!() }; v[*i as usize].clone() } None => self.eval(x)? };
            if *c == n || Some(*c) == t.alias {
                let Some(i) = as_rowid(&v).filter(|i| *i != i64::MIN || !matches!(apply(v, Aff::Integer), Real(_))) else { return Err(Fault { code: 20, message: "datatype mismatch".into(), how: None }.into()) };
                new[n] = Int(i);
                if let Some(a) = t.alias { new[a] = Int(i) }
            } else { new[*c] = apply(v, t.cols[*c].aff) }
        }
        for (i, v) in new.into_iter().enumerate() { self.regs[to.new + i] = v }
        self.make(to)?;
        let changed: Vec<usize> = set.iter().map(|s| s.0).collect();
        if t.view.is_some() { return self.fire(to, Time::Instead, 1, &changed) }
        if !t.triggers.is_empty() {
            if !self.fire(to, Time::Before, 1, &changed)? { return Ok(false) }
            // the trigger may have changed the row, or removed it
            if !self.load(to, id)? { return Ok(false) }
        }
        if !self.check(to, or, None)? { return Ok(false) }
        let mut hit = None;
        if matches!(self.store(to, or, Some(id), &[], 0, &mut hit)?, Added::Skipped) { return Ok(false) }
        self.children(to)?;
        self.parents(to, true)?;
        if !t.triggers.is_empty() { self.fire(to, Time::After, 1, &changed)?; }
        Ok(true)
    }
    pub fn change(&mut self, p: &ChangePlan, sink: Sink) -> Res<i64> {
        self.or = p.or;
        let to = &p.to;
        let t = to.t.clone();
        self.target = (t.db, t.root);
        // which rows, and for some statements with what
        let mut rows: Vec<super::Row> = vec![];
        let c = &p.source;
        // deleting everything needs no look at the rows
        let plain = p.set.is_none() && p.ret.is_none() && t.triggers.is_empty() && p.order.is_empty() && p.limit.is_none() && c.pre.is_empty() && c.levels.len() == 1 && c.levels[0].tests.is_empty() && c.levels[0].quick.is_empty() && t.view.is_none() && !(self.c.foreign_keys && self.c.referenced(&t));
        if plain && matches!(&c.levels[0].access, Access::Scan(_)) || plain && matches!(&c.levels[0].access, Access::Index { eq, lo: None, hi: None, .. } if eq.is_empty()) {
            let n = self.c.dbs[t.db].file.count(t.root)? as i64;
            let f = &mut self.c.dbs[t.db].file;
            f.clear(t.root)?;
            for ix in &t.indexes { f.clear(ix.root)? }
            return Ok(n);
        }
        if let Some(l) = p.lean.as_ref().filter(|l| l.free || !self.c.foreign_keys) {
            let mut done = 0;
            if l.stream && !matches!(p.source.levels[0].access, Access::Rowid(_)) && !self.c.world.case { self.sweep(p, l, &mut done)? } else if let (true, Access::Rowid(x), true) = (l.stream, &p.source.levels[0].access, { let l = &p.source.levels[0]; p.source.pre.is_empty() && l.on.is_empty() && l.tests.iter().all(|x| l.found_by(x, t.alias)) && l.quick.is_empty() }) {
                let v = self.eval(x)?;
                if let Some(id) = super::exec::as_rowid(&v) { self.lean_one(p, l, id, &mut done)? }
            } else if l.stream { self.plain_core(&p.source, &mut |run, r| { run.lean_one(p, l, to_int(&r[0]), &mut done)?; Ok(true) })?; } else { self.gather(p, &mut rows)?; for r in &rows { self.lean_one(p, l, to_int(&r[0]), &mut done)? } }
            return Ok(done);
        }
        self.gather(p, &mut rows)?;
        let mut done = 0;
        let mut given: Vec<Vec<Cell>> = vec![];
        // in the order of their keys, unless the rows change while they are being found. A row that
        // several rows of FROM match takes the last of them
        if t.view.is_none() && p.order.is_empty() && (p.early || !self.passing(p)) {
            let parts: Vec<crate::sqlite::Part> = t.clustered.as_ref().map_or(vec![], |c| c.parts[..c.own].to_vec());
            let key = |a: &super::Row, b: &super::Row| crate::sqlite::compare_keys(&a[..p.width], &b[..p.width], &parts);
            if p.early { rows.reverse() }
            if !rows.is_sorted_by(|a, b| key(a, b).is_lt()) { rows.sort_by(|a, b| key(a, b)); rows.dedup_by(|b, a| key(a, b).is_eq()) }
        }
        let mut seen = std::collections::HashSet::new();
        for r in rows {
            let id = match (&t.clustered, t.view.is_some()) { (_, true) => Id::Row(0), (None, _) => Id::Row(to_int(&r[0])), _ => Id::Key(r[..p.width].to_vec()) };
            if p.early && t.view.is_none() { let mut k = vec![]; for c in &r[..p.width] { super::func::hash_key(c, Collation::Binary, &mut k) } if !seen.insert(k) { continue } }
            if t.view.is_some() { for (i, v) in r[..p.width].iter().enumerate() { self.regs[to.old + i] = v.clone() } } else if !self.load(to, &id)? { continue }
            let ok = match &p.set { Some(s) => self.update_row(to, &id, s, p.early.then_some(&r[..]), p.or)?, None if t.view.is_some() => self.fire(to, Time::Instead, 2, &[])?, None => self.delete_row(to, &id, true)? };
            if !ok { continue }
            // what a trigger does instead does not count
            if t.view.is_none() { self.count(&mut done) }
            if let Some(r) = &p.ret { given.push(r.out.iter().map(|x| self.eval(x)).collect::<Res<_>>()?) }
        }
        for g in given { sink(self, &g)?; }
        let _ = &p.ret;
        Ok(done)
    }
    /// Does SQLite change each row as soon as it finds it?
    fn passing(&self, p: &ChangePlan) -> bool {
        let (t, Some(set)) = (&p.to.t, &p.set) else { return false };
        let of_key = |c: usize| match &t.clustered { None => c == t.cols.len() || Some(c) == t.alias, Some(k) => k.cols[..k.own].iter().any(|(k, _)| matches!(k, Key::Col(d) if *d == c)) };
        let swaps = p.or == Some(Conflict::Replace) || p.or.is_none() && t.indexes.iter().chain(&t.clustered).any(|i| i.unique == Some(Conflict::Replace));
        let l = &p.source.levels[0];
        let used = match &l.access { Access::Index { ix, .. } => !ix.cols.iter().any(|(k, _)| match k { Key::Col(c) => set.iter().any(|s| s.0 == *c), Key::Rowid => false, Key::Expr(_) => true }), _ => true };
        p.ret.is_none() && t.triggers.is_empty() && !swaps && used && !set.iter().any(|s| of_key(s.0))
            && !(self.c.foreign_keys && (!t.fks.is_empty() || !self.c.pointing(t).is_empty()))
            && p.source.levels.iter().flat_map(|l| l.on.iter().chain(&l.tests).chain(l.quick.iter().map(|q| &q.all))).chain(&p.source.pre).all(super::plan::simple)
    }
    fn gather(&mut self, p: &ChangePlan, rows: &mut Vec<super::Row>) -> Res<()> {
        let num = |run: &mut Self, x: &Option<X>| -> Res<Option<i64>> { match x { Some(x) => { let v = run.eval(x)?; match apply(v, Aff::Numeric) { Int(i) => Ok(Some(i)), _ => Err(Fault { code: 20, message: "datatype mismatch".into(), how: None }.into()) } } None => Ok(None) } };
        let (limit, skip) = (num(self, &p.limit)?, num(self, &p.offset)?);
        self.plain_core(&p.source, &mut |_, r| { rows.push(r.into()); Ok(true) })?;
        if !p.order.is_empty() { rows.sort_by(|a, b| p.order.iter().map(|o| super::exec::sort_cmp(&a[o.x], &b[o.x], o.desc, o.first, o.coll)).find(|o| o.is_ne()).unwrap_or(std::cmp::Ordering::Equal)) }
        if let Some(s) = skip { rows.drain(..(s.max(0) as usize).min(rows.len())); }
        if let Some(l) = limit.filter(|l| *l >= 0) { rows.truncate(l as usize) }
        Ok(())
    }

    // ---- triggers ----

    /// Runs the triggers of an event (0 insert, 1 update, 2 delete) on the rows in `old` and
    /// `new`. `false` if one said RAISE(IGNORE).
    fn fire(&mut self, to: &Target, time: Time, event: u8, changed: &[usize]) -> Res<bool> {
        let t = &to.t;
        let wants = |g: &Trigger| g.time == time && match (&g.event, event) { (Event::Insert, 0) | (Event::Delete, 2) => true, (Event::Update(v), 1) => v.is_empty() || v.iter().any(|n| t.col(n).is_some_and(|c| changed.contains(&c))), _ => false };
        if !t.triggers.iter().any(|g| wants(g)) { return Ok(true) }
        let n = t.cols.len() + 1;
        for g in t.triggers.iter().rev().filter(|g| wants(g)).cloned().collect::<Vec<_>>() {
            let key = (Rc::as_ptr(&g) as usize, event, self.or.map_or(0, |o| o as u8 + 1));
            // a trigger does not set itself off again unless that was asked for
            if !self.c.recursive && self.c.firing.contains(&key.0) { continue }
            if self.c.depth >= 1000 { return fail("triggers nested too deep") }
            let progs = match self.c.programs.get(&key) { Some(p) => p.clone(), None => self.c.make_trigger(&g, t, key, self.or)? };
            let mut frame: Vec<Cell> = Vec::with_capacity(2 * n);
            frame.extend(if event == 0 { vec![Null; n] } else { self.regs[to.old..to.old + n].to_vec() });
            frame.extend(if event == 2 { vec![Null; n] } else { self.regs[to.new..to.new + n].to_vec() });
            self.c.depth += 1;
            self.c.firing.push(key.0);
            let last = self.c.world.last;
            let r = (|| -> Res<()> {
                for (i, p) in progs.iter().enumerate() {
                    let mut ok = true;
                    let changes = self.c.start(p, frame.clone(), Rc::from([]), &mut |_, r| { if i == 0 { ok = truth(&r[0]) == Some(true) } Ok(true) })?;
                    if i == 0 && !ok { break }
                    if i > 0 { self.c.world.changes = changes }
                }
                Ok(())
            })();
            self.c.world.last = last;
            self.c.depth -= 1;
            self.c.firing.pop();
            match r { Err(e) if e.how == Some(Conflict::Ignore) && e.code == 1 => return Ok(false), r => r? }
        }
        Ok(true)
    }

    // ---- foreign keys ----

    /// The row in `new` must have its parents, now or when it is checked again.
    fn children(&mut self, to: &Target) -> Res<()> {
        if !self.c.foreign_keys || to.t.fks.is_empty() { return Ok(()) }
        for (i, f) in to.t.fks.iter().enumerate() {
            if let Some(root) = to.elders[i] {
                let v = &self.regs[to.new + f.cols[0]];
                if matches!(v, Null) { continue }
                if let Some(id) = as_rowid(v) { if self.c.dbs[to.t.db].file.has(root, id)? { continue } }
            }
            let vals: Vec<Cell> = f.cols.iter().map(|c| self.regs[to.new + c].clone()).collect();
            if vals.iter().any(|v| matches!(v, Null)) {
                // it needs no parent, but there must be something that could be one
                let Some(p) = self.c.dbs[to.t.db].schema.tables.get(&f.f.table.to_lowercase()).cloned() else { return fail(format!("no such table: main.{}", f.f.table)) };
                self.c.refs(&to.t, f, &p)?;
                continue;
            }
            let d = Due { child: to.t.clone(), fk: i, vals };
            if !self.c.has_parent(&d)? { self.c.owe(d) }
        }
        Ok(())
    }
    /// The same before the row goes in, for a statement that could not take it out again.
    fn orphan(&mut self, to: &Target) -> Res<()> {
        self.children(to)?;
        if self.c.due.is_empty() { return Ok(()) }
        self.c.due.clear();
        Err(constraint(787, "FOREIGN KEY constraint failed".into(), Conflict::Abort))
    }
    /// The row in `old` is gone or has changed: see to the rows that point to it.
    fn parents(&mut self, to: &Target, update: bool) -> Res<()> {
        if !self.c.foreign_keys { return Ok(()) }
        for (child, i) in self.c.pointing(&to.t) {
            let f = &child.fks[i];
            let refs = match self.c.refs(&child, f, &to.t) {
                Ok(r) => r,
                // nothing that it names has changed, so it does not matter that it makes no sense
                Err(_) if update && (if f.f.refs.is_empty() { to.t.pk() } else { f.f.refs.iter().filter_map(|n| to.t.col(n)).collect() }).iter().all(|c| self.regs[to.old + c] == self.regs[to.new + c]) => continue,
                Err(e) => return Err(e),
            };
            let old: Vec<Cell> = refs.iter().map(|c| self.regs[to.old + c].clone()).collect();
            if old.iter().any(|v| matches!(v, Null)) { continue }
            let new: Vec<Cell> = refs.iter().map(|c| self.regs[to.new + c].clone()).collect();
            if update && refs.iter().zip(old.iter().zip(&new)).all(|(c, (a, b))| crate::sqlite::compare(a, b, to.t.cols[*c].coll).is_eq()) { continue }
            let act = if update { f.f.update } else { f.f.delete };
            let q = |s: &str| format!("\"{}\"", s.replace('"', "\"\""));
            let col = |k: usize| q(&child.cols[f.cols[k]].name);
            let wher = |from: usize| (0..old.len()).map(|k| format!("{} = ?{}", col(k), from + k + 1)).collect::<Vec<_>>().join(" AND ");
            let name = q(&child.name);
            let d = Due { child: child.clone(), fk: i, vals: old.clone() };
            if self.c.depth > 1000 { return fail("triggers nested too deep") }
            self.c.depth += 1;
            let r = match act {
                Action::None => { if self.c.has_child(&d)? && !self.c.has_parent(&d)? { self.c.owe(d) } Ok(vec![]) }
                Action::Restrict => if self.c.has_child(&d)? { Err(constraint(1811, "FOREIGN KEY constraint failed".into(), Conflict::Abort)) } else { Ok(vec![]) },
                Action::Cascade if !update => self.c.inner(&format!("DELETE FROM {name} WHERE {}", wher(0)), child.db, &old),
                Action::Cascade => { let set = (0..new.len()).map(|k| format!("{} = ?{}", col(k), k + 1)).collect::<Vec<_>>().join(", "); let b: Vec<Cell> = new.iter().chain(&old).cloned().collect(); self.c.inner(&format!("UPDATE {name} SET {set} WHERE {}", wher(new.len())), child.db, &b) }
                Action::Null | Action::Default => { let set = (0..old.len()).map(|k| format!("{} = {}", col(k), if act == Action::Null { "NULL".to_string() } else { child.cols[f.cols[k]].default.as_ref().map_or("NULL".into(), |d| format!("({})", d.1)) })).collect::<Vec<_>>().join(", "); self.c.inner(&format!("UPDATE {name} SET {set} WHERE {}", wher(0)), child.db, &old) }
            };
            self.c.depth -= 1;
            r?;
        }
        Ok(())
    }
}

impl Conn {
    fn make_trigger(&mut self, g: &Rc<Trigger>, t: &Rc<Table>, key: (usize, u8, u8), or: Option<Conflict>) -> Res<Rc<Vec<Prog>>> {
        self.making.push(key);
        let p = self.trigger(g, t, or);
        self.making.pop();
        let p = Rc::new(p?);
        self.programs.insert(key, p.clone());
        Ok(p)
    }
    /// Compiles the triggers that a statement may set off, and those that they may. A mistake in one is known before anything happens.
    pub(super) fn foresee(&mut self, kind: &super::Kind) -> Res<()> {
        let (to, or, events) = match kind {
            super::Kind::Select(_) => return Ok(()),
            super::Kind::Insert(i) => (&i.to, i.or, std::iter::once((0, vec![])).chain(i.upserts.iter().filter_map(|u| u.set.as_ref()).map(|s| (1, s.0.iter().map(|s| s.0).collect()))).collect::<Vec<(u8, Vec<usize>)>>()),
            super::Kind::Change(c) => (&c.to, c.or, vec![c.set.as_ref().map_or((2, vec![]), |s| (1, s.iter().map(|s| s.0).collect()))]),
        };
        if to.t.triggers.is_empty() { return Ok(()) }
        for (event, changed) in events {
            for g in to.t.triggers.iter().rev() {
                let wants = match (&g.event, event) { (Event::Insert, 0) | (Event::Delete, 2) => true, (Event::Update(v), 1) => v.is_empty() || v.iter().any(|n| to.t.col(n).is_some_and(|c| changed.contains(&c))), _ => false };
                let key = (Rc::as_ptr(g) as usize, event, or.map_or(0, |o| o as u8 + 1));
                if wants && !self.programs.contains_key(&key) && !self.making.contains(&key) { self.make_trigger(g, &to.t, key, or)?; }
            }
        }
        Ok(())
    }
    /// WHEN and the statements of a trigger, which see OLD and NEW as sources further out.
    pub(super) fn trigger(&mut self, g: &Trigger, t: &Rc<Table>, or: Option<Conflict>) -> Res<Vec<Prog>> {
        let n = t.cols.len() + 1;
        let old = (g.event != Event::Insert).then(|| table_src(t, 0, "old".into(), None));
        let new = (g.event != Event::Delete).then(|| table_src(t, n, "new".into(), None));
        let s = Scope { srcs: old.into_iter().chain(new).collect(), ..Scope::default() };
        let yes = Expr { k: Ex::Lit(Int(1)), at: (0, 0) };
        let when = Stmt::Select(Rc::new(Select { first: Core::Values(vec![vec![g.when.clone().unwrap_or(yes)]]), ..Select::default() }));
        // what to do about conflicts in the statement that set it off goes for those in the trigger, whatever they say
        let body = g.body.iter().cloned().map(|mut b| { if or.is_some() { match &mut b { Stmt::Insert(i) => i.or = or, Stmt::Update(u) => u.or = or, _ => {} } } b });
        std::iter::once(when).chain(body).map(|b| self.compile(&b, "", Some(&s), 2 * n, true, Some(t.db))).collect()
    }
    /// Does a write to this table stop at once if it stops, and do nothing but change the row?
    fn plain(&self, t: &Table, or: Option<Conflict>) -> bool {
        // an expression in an index may turn out to have no value
        if t.indexes.iter().any(|i| i.filter.is_some() || i.cols.iter().any(|(k, _)| matches!(k, Key::Expr(_)))) { return false }
        t.triggers.is_empty() && t.view.is_none() && !t.auto && or != Some(Conflict::Replace) && (or.is_some() || t.pk_conflict != Conflict::Replace && t.indexes.iter().chain(&t.clustered).all(|i| i.unique != Some(Conflict::Replace)) && t.cols.iter().all(|c| c.not_null != Some(Conflict::Replace))) }
    /// Could it fail with something written?
    pub(super) fn insert_careful(&self, p: &InsertPlan) -> bool {
        let t = &p.to.t;
        let one = match &p.from { None => true, Some(s) => matches!(&s.body, Body::Values(v) if v.len() == 1) };
        !(one && p.upserts.is_empty() && self.plain(t, p.or) && t.fks.iter().all(|f| !same(&f.f.table, &t.name)))
    }
    pub(super) fn change_careful(&self, p: &ChangePlan) -> bool {
        let t = &p.to.t;
        let one = matches!(&p.source.levels[..], [l] if matches!(l.access, Access::Rowid(_)));
        !(one && self.plain(t, p.or) && (p.lean.as_ref().is_some_and(|l| l.free) || self.pointing(t).is_empty() && (p.set.is_none() || t.fks.is_empty())))
    }
    /// Foreign keys that refer to a table.
    fn pointing(&self, t: &Table) -> Vec<(Rc<Table>, usize)> { let s = &self.dbs[t.db].schema; s.names.iter().filter_map(|n| s.tables.get(n)).flat_map(|c| c.fks.iter().enumerate().filter(|(_, f)| same(&f.f.table, &t.name)).map(|(i, _)| (c.clone(), i))).collect() }
    pub fn referenced(&self, t: &Table) -> bool { !self.pointing(t).is_empty() || !t.fks.is_empty() && !self.later.is_empty() }
    fn refs(&self, child: &Table, f: &Fk, parent: &Table) -> Res<Vec<usize>> {
        let bad = || fail(format!("foreign key mismatch - \"{}\" referencing \"{}\"", child.name, f.f.table));
        let v = if f.f.refs.is_empty() { parent.pk() } else { match f.f.refs.iter().map(|n| parent.col(n)).collect::<Option<Vec<_>>>() { Some(v) => v, None => return bad() } };
        let is = |ix: &Index| ix.unique.is_some() && ix.filter.is_none() && ix.own == v.len() && v.iter().all(|c| ix.cols[..ix.own].iter().any(|(k, _)| matches!(k, Key::Col(i) if i == c)));
        if v.len() != f.cols.len() || !(v.len() == 1 && parent.alias == Some(v[0]) || parent.clustered.as_ref().is_some_and(|c| is(c)) || parent.indexes.iter().any(|i| is(i))) { return bad() }
        Ok(v)
    }
    fn has_parent(&mut self, d: &Due) -> Res<bool> {
        let f = &d.child.fks[d.fk];
        let Some(p) = self.dbs[d.child.db].schema.tables.get(&f.f.table.to_lowercase()).cloned() else { return fail(format!("no such table: main.{}", f.f.table)) };
        let refs = self.refs(&d.child, f, &p)?;
        let q = |s: &str| format!("\"{}\"", s.replace('"', "\"\""));
        let vals: Vec<Cell> = d.vals.iter().zip(&refs).map(|(v, c)| apply(v.clone(), p.cols[*c].aff)).collect();
        let sql = format!("SELECT 1 FROM {} WHERE {} LIMIT 1", q(&p.name), refs.iter().enumerate().map(|(k, c)| format!("{} = ?{}", q(&p.cols[*c].name), k + 1)).collect::<Vec<_>>().join(" AND "));
        Ok(!self.inner(&sql, p.db, &vals)?.is_empty())
    }
    fn has_child(&mut self, d: &Due) -> Res<bool> {
        let (c, f) = (&d.child, &d.child.fks[d.fk]);
        let q = |s: &str| format!("\"{}\"", s.replace('"', "\"\""));
        let sql = format!("SELECT 1 FROM {} WHERE {} LIMIT 1", q(&c.name), f.cols.iter().enumerate().map(|(k, i)| format!("{} = ?{}", q(&c.cols[*i].name), k + 1)).collect::<Vec<_>>().join(" AND "));
        Ok(!self.inner(&sql, c.db, &d.vals)?.is_empty())
    }
    fn owe(&mut self, d: Due) { if self.defer || d.child.fks[d.fk].f.deferred { self.later.push(d) } else { self.due.push(d) } }
    pub fn settle_due(&mut self) -> Res<()> { let v = std::mem::take(&mut self.due); self.check_due(&v) }
    pub fn check_due(&mut self, v: &[Due]) -> Res<()> { for d in v { if self.has_child(d)? && !self.has_parent(d)? { return Err(constraint(787, "FOREIGN KEY constraint failed".into(), Conflict::Abort)) } } Ok(()) }
}
#[allow(dead_code)]
fn unused(_: &Kind) { let _ = parse::expression; }
