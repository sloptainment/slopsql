//! Syntax tree (ISO's production names, see dialect/slopsql.bnf for the rest) to `ast`.
use super::ast::*;
use super::value::*;
use crate::earley::{Kind, Tree};
use crate::rules;

pub struct Lower<'a> { pub sql: &'a str, pub t: &'a Tree, /** the position and number of each `?` */ pub args: &'a [(usize, usize)] }

type Names = &'static [&'static str];
const QUERY: Names = &["query expression", "subquery"];

impl<'a> Lower<'a> {
    fn kids(&self, n: u32) -> &'a [u32] { self.t.kids(n) }
    fn name(&self, n: u32) -> &'static str { self.t.name(n) }
    fn text(&self, n: u32) -> &'a str { self.t.text(n, self.sql) }
    fn pos(&self, n: u32) -> usize { self.t.nodes[n as usize].start }
    fn is_tok(&self, n: u32) -> bool { self.t.nodes[n as usize].kind == Kind::Token }
    fn kid(&self, n: u32, name: &str) -> Option<u32> { self.kids(n).iter().copied().find(|k| self.name(*k) == name) }
    fn need(&self, n: u32, name: &str) -> Res<u32> { self.kid(n, name).map_or_else(|| self.no(n), Ok) }
    /// The keywords written directly in this node.
    fn words(&self, n: u32) -> Vec<String> { self.kids(n).iter().filter(|k| self.is_tok(**k)).map(|k| self.text(*k).to_uppercase()).collect() }
    fn has(&self, n: u32, w: &str) -> bool { self.kids(n).iter().any(|k| self.is_tok(*k) && self.text(*k).eq_ignore_ascii_case(w)) }
    fn up(&self, n: u32) -> String { self.text(n).split_whitespace().collect::<Vec<_>>().join(" ").to_uppercase() }
    /// Nearest descendants with one of these names, in order, not looking inside `stop`.
    fn find(&self, n: u32, names: &[&str], stop: &[&str]) -> Vec<u32> {
        let (mut out, mut st) = (vec![], self.kids(n).iter().rev().copied().collect::<Vec<_>>());
        while let Some(k) = st.pop() {
            let nm = self.name(k);
            if names.contains(&nm) { out.push(k) } else if !stop.contains(&nm) { st.extend(self.kids(k).iter().rev()) }
        }
        out
    }
    fn one(&self, n: u32, names: &[&str], stop: &[&str]) -> Option<u32> { self.find(n, names, stop).into_iter().next() }
    /// Children that are not punctuation or keywords.
    fn parts(&self, n: u32) -> Vec<u32> {
        self.kids(n).iter().copied().filter(|k| !self.is_tok(*k) && !matches!(self.name(*k), "comma" | "left paren" | "right paren" | "period" | "left bracket or trigraph" | "right bracket or trigraph")).collect()
    }
    fn no<T>(&self, n: u32) -> Res<T> {
        let mut n = n;
        while let [k] = self.kids(n) { if self.is_tok(*k) { break } n = *k }
        unsupported::<T>(format!("<{}>", self.name(n))).map_err(|e| e.at(self.pos(n)))
    }

    // ---- names ----

    fn ident(&self, n: u32) -> Res<String> { rules::normal(self.text(n)).or_else(|m| err("42602", m)) }
    /// All identifiers under `n`.
    fn idents(&self, n: u32) -> Res<Vec<String>> {
        const ID: &[&str] = &["regular identifier", "delimited identifier", "Unicode delimited identifier"];
        if ID.contains(&self.name(n)) { return Ok(vec![self.ident(n)?]) }
        self.find(n, ID, &[]).into_iter().map(|i| self.ident(i)).collect()
    }
    fn dotted(&self, n: u32) -> Res<String> { Ok(self.idents(n)?.join(".")) }
    fn list(&self, n: Option<u32>) -> Res<Vec<String>> { n.map_or(Ok(vec![]), |n| self.idents(n)) }

    // ---- statements ----

    pub fn stmt(&self) -> Res<Stmt> {
        let mut n = 0;
        loop {
            match self.name(n) {
                "direct SQL statement" | "directly executable statement" | "direct SQL data statement" | "SQL schema statement" | "SQL schema definition statement"
                | "SQL schema manipulation statement" | "SQL transaction statement" | "SQL session statement" | "SQL connection statement" => n = self.kids(n)[0],
                _ => break,
            }
        }
        self.statement(n)
    }
    fn statement(&self, n: u32) -> Res<Stmt> {
        let words = self.words(n);
        let w = |x: &str| words.iter().any(|w| w == x);
        Ok(match self.name(n) {
            "direct select statement: multiple rows" => {
                let q = self.one(n, &["query expression"], &[]);
                if self.one(n, &["updatability clause", "locking clause"], &["query expression"]).is_some_and(|u| !self.has(u, "READ")) { return unsupported("row locking") }
                Stmt::Query(self.query(q.unwrap())?)
            }
            "table definition" => self.create_table(n)?,
            "view definition" => {
                let q = self.query(self.need(n, "query expression")?)?;
                let name = self.dotted(self.need(n, "table name")?)?;
                let cols = self.list(self.kid(n, "view specification"))?;
                if self.has(n, "CHECK") { return unsupported("WITH CHECK OPTION") }
                Stmt::CreateView { name, cols, replace: w("REPLACE"), query: if w("RECURSIVE") { return unsupported("CREATE RECURSIVE VIEW") } else { q } }
            }
            "index definition" => {
                let name = self.kid(n, "qualified identifier").map(|i| self.ident(i)).transpose()?.unwrap_or_default();
                let specs = self.find(n, &["sort specification"], &[]);
                // expression indexes are accepted; there is nothing for them to speed up
                let cols: Option<Vec<String>> = specs.iter().map(|s| match self.expr(self.need(*s, "sort key").ok()?).ok()?.kind { ExprKind::Column(c) if c.len() == 1 => Some(c[0].clone()), _ => None }).collect();
                if w("UNIQUE") && (cols.is_none() || self.kid(n, "where clause").is_some()) { return unsupported("a unique index on an expression or with WHERE") }
                Stmt::CreateIndex { unique: w("UNIQUE"), name, table: self.dotted(self.need(n, "table name")?)?, cols, if_not_exists: w("EXISTS") }
            }
            "drop table statement" | "drop view statement" | "drop index statement" => {
                let names = self.kids(n).iter().filter(|k| self.name(**k) == "table name").map(|k| self.dotted(*k)).collect::<Res<_>>()?;
                let kind = match words[1].as_str() { "TABLE" => "table", "VIEW" => "view", _ => "index" };
                Stmt::Drop { kind, names, if_exists: w("EXISTS"), cascade: self.kid(n, "drop behavior").is_some_and(|d| self.up(d) == "CASCADE") }
            }
            "alter table statement" => {
                let a = self.need(n, "alter table action")?;
                Stmt::Alter { table: self.dotted(self.need(n, "table name")?)?, action: self.alter(a)? }
            }
            "insert statement" => self.insert(n)?,
            "update statement: searched" | "delete statement: searched" => {
                if w("PORTION") { return unsupported("FOR PORTION OF") }
                let table = self.dotted(self.need(n, "target table")?)?;
                let alias = self.kid(n, "correlation name").map(|c| self.ident(c)).transpose()?;
                let filter = self.kid(n, "search condition").map(|c| self.expr(c)).transpose()?;
                let returning = self.returning(n)?;
                let with = self.kid(n, "with clause").map_or(Ok(vec![]), |w| Ok(self.with(w)?.0))?;
                if self.name(n).starts_with("update") {
                    let set = self.assigns(self.need(n, "set clause list")?)?;
                    let from = self.kid(n, "from clause").map_or(Ok(vec![]), |f| self.from_list(f))?;
                    Stmt::Update { table, alias, set, from, filter, returning, with }
                } else {
                    let using = if self.kid(n, "table reference list").is_some() { self.from_list(n)? } else { vec![] };
                    Stmt::Delete { table, alias, using, filter, returning, with }
                }
            }
            "merge statement" => {
                let mut whens = vec![];
                for m in self.find(n, &["merge when matched clause", "merge when not matched clause"], &[]) {
                    let cond = self.kid(m, "search condition").map(|c| self.expr(c)).transpose()?;
                    let matched = self.name(m) == "merge when matched clause";
                    let act = if let Some(i) = self.kid(m, "merge insert specification") {
                        let vals = self.parts(self.need(i, "merge insert value list")?).into_iter().map(|v| self.expr(v)).collect::<Res<_>>()?;
                        MergeAct::Insert(self.list(self.kid(i, "insert column list"))?, vals)
                    } else if let Some(u) = self.one(m, &["merge update specification"], &["search condition"]) {
                        MergeAct::Update(self.assigns(self.need(u, "set clause list")?)?)
                    } else { MergeAct::Delete };
                    whens.push((matched, cond, act));
                }
                Stmt::Merge {
                    table: self.dotted(self.need(n, "target table")?)?,
                    alias: self.kid(n, "merge correlation name").map(|c| self.ident(c)).transpose()?,
                    using: self.from(self.need(n, "table reference")?)?,
                    on: self.expr(self.need(n, "search condition")?)?,
                    whens,
                }
            }
            "truncate table statement" => Stmt::Truncate(self.dotted(self.need(n, "target table")?)?),
            "start transaction statement" => Stmt::Begin,
            "commit statement" | "rollback statement" if w("CHAIN") && !w("NO") => return unsupported("AND CHAIN"),
            "commit statement" => Stmt::Commit,
            "rollback statement" => Stmt::Rollback(self.kid(n, "savepoint clause").map(|s| self.idents(s).map(|v| v[0].clone())).transpose()?),
            "savepoint statement" => Stmt::Savepoint(self.idents(n)?.remove(0)),
            "release savepoint statement" => Stmt::Release(self.idents(n)?.remove(0)),
            _ => return self.no(n),
        })
    }

    fn create_table(&self, n: u32) -> Res<Stmt> {
        let name = self.dotted(self.need(n, "table name")?)?;
        let if_not_exists = self.has(n, "EXISTS");
        if let Some(q) = self.kid(n, "query expression") { return Ok(Stmt::CreateTableAs { name, cols: vec![], query: self.query(q)?, data: !self.has(n, "DATA") || !self.words(n).ends_with(&["NO".into(), "DATA".into()]), if_not_exists }) }
        if self.has(n, "WITH") { return unsupported("system versioning") }
        let src = self.kids(self.need(n, "table contents source")?)[0];
        match self.name(src) {
            "as subquery clause" => {
                let data = !self.has(self.need(src, "with or without data")?, "NO");
                Ok(Stmt::CreateTableAs { name, cols: self.list(self.kid(src, "column name list"))?, query: self.query(self.need(src, "table subquery")?)?, data, if_not_exists })
            }
            "table element list" => {
                let (mut cols, mut constraints) = (vec![], vec![]);
                for e in self.parts(src) {
                    let e = self.kids(e)[0];
                    match self.name(e) {
                        "column definition" => cols.push(self.column(e, &mut constraints)?),
                        "table constraint definition" => constraints.push(self.constraint(e)?),
                        _ => return self.no(e),
                    }
                }
                Ok(Stmt::CreateTable { name, cols, constraints, if_not_exists })
            }
            _ => self.no(src),
        }
    }

    fn column(&self, n: u32, cons: &mut Vec<(Option<String>, Constraint)>) -> Res<Column> {
        let name = self.ident(self.need(n, "column name")?)?;
        let ty = self.kids(n).iter().copied().find(|k| matches!(self.name(*k), "data type" | "data type or domain name"));
        let Some(ty) = ty else { return err("42601", format!("column {name} has no type")).map_err(|e| e.at(self.pos(n))) };
        let mut c = Column { name: name.clone(), ty: Type::Text, default: None, not_null: false, identity: None, generated: None };
        match self.up(ty).as_str() {
            "SERIAL" | "SERIAL4" => { c.ty = Type::Int; c.identity = Some(false); c.not_null = true }
            "BIGSERIAL" | "SERIAL8" => { c.ty = Type::BigInt; c.identity = Some(false); c.not_null = true }
            "SMALLSERIAL" | "SERIAL2" => { c.ty = Type::SmallInt; c.identity = Some(false); c.not_null = true }
            _ => c.ty = self.ty(ty)?,
        }
        for k in self.kids(n) {
            let k = if self.name(*k) == "column option" { self.kids(*k)[0] } else { *k };
            match self.name(k) {
                "default clause" => c.default = Some(self.default_value(k)?),
                "identity column specification" => {
                    if self.kid(k, "common sequence generator options").is_some() { return unsupported("identity options") }
                    c.identity = Some(self.has(k, "ALWAYS"));
                    c.not_null = true;
                }
                "generation clause" => c.generated = Some(self.expr(self.one(k, &["value expression"], &[]).unwrap())?),
                "collate clause" => return self.no(k),
                "column constraint definition" => {
                    let label = self.kid(k, "constraint name definition").map(|l| self.idents(l).map(|v| v.join("."))).transpose()?;
                    let b = self.need(k, "column constraint")?;
                    if self.has(b, "NULL") { c.not_null = true; continue }
                    let b = self.kids(b)[0];
                    let one = vec![name.clone()];
                    cons.push((label, match self.name(b) {
                        "unique specification" => Constraint::Unique(one, self.has(b, "PRIMARY")),
                        "check constraint definition" => self.check(b)?,
                        "references specification" => self.references(b, one)?,
                        _ => return self.no(b),
                    }));
                }
                "system time period start column specification" | "system time period end column specification" => return self.no(k),
                _ => {}
            }
        }
        Ok(c)
    }
    fn default_value(&self, k: u32) -> Res<Expr> {
        let o = self.need(k, "default option")?;
        if self.is_tok(self.kids(o)[0]) || self.name(self.kids(o)[0]) == "implicitly typed value specification" { return self.leaf(o) }
        self.expr(o)
    }
    fn check(&self, n: u32) -> Res<Constraint> {
        let c = self.need(n, "search condition")?;
        Ok(Constraint::Check(self.expr(c)?, self.text(c).split_whitespace().collect::<Vec<_>>().join(" ")))
    }
    fn references(&self, n: u32, cols: Vec<String>) -> Res<Constraint> {
        let r = self.need(n, "referenced table and columns")?;
        let act = |rule: &str| -> Action {
            match self.one(n, &[rule], &[]).and_then(|r| self.kid(r, "referential action")).map(|a| self.up(a)).as_deref() {
                Some("CASCADE") => Action::Cascade, Some("RESTRICT") => Action::Restrict, Some("SET NULL") => Action::SetNull, Some("SET DEFAULT") => Action::SetDefault, _ => Action::NoAction,
            }
        };
        if self.kid(n, "match type").is_some_and(|m| self.up(m) != "SIMPLE") { return unsupported("MATCH FULL or PARTIAL") }
        if self.one(r, &["referenced period specification"], &[]).is_some() { return unsupported("PERIOD") }
        Ok(Constraint::Foreign(ForeignKey { cols, table: self.dotted(self.need(r, "table name")?)?, refs: self.list(self.kid(r, "referenced column list"))?, delete: act("delete rule"), update: act("update rule") }))
    }
    fn constraint(&self, n: u32) -> Res<(Option<String>, Constraint)> {
        let label = self.kid(n, "constraint name definition").map(|l| self.idents(l).map(|v| v.join("."))).transpose()?;
        let b = self.kids(self.need(n, "table constraint")?)[0];
        Ok((label, match self.name(b) {
            "unique constraint definition" => {
                if self.has(b, "VALUE") || self.kid(b, "without overlap specification").is_some() || self.kid(b, "unique null treatment").is_some() { return self.no(b) }
                Constraint::Unique(self.idents(self.need(b, "unique column list")?)?, self.has(self.need(b, "unique specification")?, "PRIMARY"))
            }
            "check constraint definition" => self.check(b)?,
            "referential constraint definition" => {
                if self.kid(b, "referencing period specification").is_some() { return unsupported("PERIOD") }
                self.references(self.need(b, "references specification")?, self.idents(self.need(b, "referencing column list")?)?)?
            }
            _ => return self.no(b),
        }))
    }
    fn alter(&self, a: u32) -> Res<Alter> {
        if self.has(a, "RENAME") {
            let to = self.ident(self.need(a, "identifier")?)?;
            return Ok(match self.kid(a, "column name") { Some(c) => Alter::RenameColumn(self.ident(c)?, to), None => Alter::Rename(to) });
        }
        let k = self.kids(a)[0];
        Ok(match self.name(k) {
            "add column definition" => { let mut cons = vec![]; let c = self.column(self.need(k, "column definition")?, &mut cons)?; Alter::Add(c, cons) }
            "drop column definition" => Alter::Drop(self.ident(self.need(k, "column name")?)?, self.has(k, "EXISTS")),
            "add table constraint definition" => { let (l, c) = self.constraint(self.need(k, "table constraint definition")?)?; Alter::Constraint(l, c) }
            "drop table constraint definition" => Alter::DropConstraint(self.idents(self.need(k, "constraint name")?)?.join(".")),
            "alter column definition" => {
                let c = self.ident(self.need(k, "column name")?)?;
                let x = self.kids(self.need(k, "alter column action")?)[0];
                match self.name(x) {
                    "set column default clause" => Alter::Default(c, Some(self.default_value(self.need(x, "default clause")?)?)),
                    "drop column default clause" => Alter::Default(c, None),
                    "set column not null clause" => Alter::NotNull(c, true),
                    "drop column not null clause" => Alter::NotNull(c, false),
                    "alter column data type clause" => Alter::Type(c, self.ty(self.need(x, "data type")?)?),
                    _ => return self.no(x),
                }
            }
            _ => return self.no(k),
        })
    }

    fn insert(&self, n: u32) -> Res<Stmt> {
        let src = self.kids(self.need(n, "insert columns and source")?)[0];
        let cols = self.list(self.kid(src, "insert column list"))?;
        let user_value = self.kid(src, "override clause").is_some_and(|o| self.has(o, "SYSTEM"));
        let source = match self.name(src) {
            "from default" => Source::Defaults,
            "from subquery" => Source::Query(self.query(self.need(src, "query expression")?)?),
            _ => Source::Query(plain(Body::Values(self.rows(self.need(src, "contextually typed table value constructor")?)?))),
        };
        let conflict = self.kid(n, "on conflict clause").map(|c| -> Res<Conflict> {
            let t = self.kid(c, "conflict target");
            if t.is_some_and(|t| self.has(t, "CONSTRAINT") || self.kid(t, "where clause").is_some()) { return unsupported("this ON CONFLICT target") }
            let a = self.need(c, "conflict action")?;
            let filter = self.kid(a, "where clause").map(|w| self.expr(self.need(w, "search condition")?)).transpose()?;
            let update = self.kid(a, "set clause list").map(|s| Ok::<_, Error>((self.assigns(s)?, filter))).transpose()?;
            Ok(Conflict { cols: self.list(t)?, update })
        }).transpose()?;
        Ok(Stmt::Insert { table: self.dotted(self.need(n, "insertion target")?)?, alias: self.kid(n, "correlation name").map(|c| self.ident(c)).transpose()?, cols, source, conflict, returning: self.returning(n)?, user_value })
    }
    fn returning(&self, n: u32) -> Res<Vec<Item>> { self.kid(n, "returning clause").map_or(Ok(vec![]), |r| self.items(self.need(r, "select list")?)) }
    fn assigns(&self, n: u32) -> Res<Vec<Assign>> {
        self.find(n, &["set clause"], &[]).into_iter().map(|c| {
            let pos = self.pos(c);
            if let Some(m) = self.kid(c, "multiple column assignment") {
                return Ok(Assign { cols: self.idents(self.need(m, "set target list")?)?, value: self.expr(self.need(m, "assigned row")?)?, pos });
            }
            let t = self.need(c, "set target")?;
            if self.one(t, &["mutated set clause", "left bracket or trigraph"], &[]).is_some() { return self.no(t) }
            Ok(Assign { cols: self.idents(t)?, value: self.expr(self.need(c, "update source")?)?, pos })
        }).collect()
    }

    // ---- queries ----

    pub fn query(&self, n: u32) -> Res<Query> {
        if self.name(n) != "query expression" && self.name(n) != "query primary" {
            let q = self.one(n, &["query expression"], &[]);
            return q.map_or_else(|| self.no(n), |q| self.query(q));
        }
        let (with, recursive) = self.kid(n, "with clause").map_or(Ok((vec![], false)), |w| self.with(w))?;
        let body = match self.kid(n, "query expression body") { Some(b) => self.body(b)?, None => self.body(self.kids(n)[0])? };
        let order = self.kid(n, "order by clause").map_or(Ok(vec![]), |o| self.order(o))?;
        let l = self.kid(n, "limit clause").unwrap_or(n);
        let (mut limit, mut offset, mut ties) = (None, None, false);
        if let Some(f) = self.kid(l, "fetch first clause") {
            ties = self.has(f, "TIES");
            let q = self.kid(f, "fetch first quantity");
            if q.is_some_and(|q| self.kid(q, "fetch first percentage").is_some()) { return unsupported("FETCH ... PERCENT") }
            limit = Some(q.map_or(Ok(lit(Value::Int(1), Type::BigInt)), |q| self.expr(q))?);
        }
        if let Some(c) = self.kid(l, "limit count") { if !self.has(c, "ALL") { limit = Some(self.expr(c)?) } }
        if let Some(o) = self.kid(l, "value expression") { offset = Some(self.expr(o)?) }
        if let Some(o) = self.kid(l, "result offset clause") { offset = Some(self.expr(self.need(o, "offset row count")?)?) }
        Ok(Query { with, recursive, body, order, limit, offset, ties })
    }
    fn with(&self, n: u32) -> Res<(Vec<Cte>, bool)> {
        let v = self.find(n, &["with list element"], &[]).into_iter().map(|e| {
            if self.kid(e, "search or cycle clause").is_some() { return unsupported("SEARCH and CYCLE") }
            Ok(Cte { name: self.ident(self.need(e, "query name")?)?, cols: self.list(self.kid(e, "with column list"))?, query: self.query(self.need(e, "table subquery")?)? })
        }).collect::<Res<_>>()?;
        Ok((v, self.has(n, "RECURSIVE")))
    }
    fn body(&self, n: u32) -> Res<Body> {
        let k = self.kids(n);
        match self.name(n) {
            "query expression body" | "query term" if k.len() > 1 => {
                if self.kid(n, "corresponding spec").is_some() { return unsupported("CORRESPONDING") }
                let op = if self.has(n, "UNION") { SetOp::Union } else if self.has(n, "EXCEPT") { SetOp::Except } else { SetOp::Intersect };
                Ok(Body::Set(op, self.has(n, "ALL"), Box::new(plain(self.body(k[0])?)), Box::new(plain(self.body(*k.last().unwrap())?))))
            }
            "query primary" if k.len() > 1 => Ok(Body::Nested(Box::new(self.query(n)?))),
            "query specification" => Ok(Body::Select(Box::new(self.select(n)?))),
            "table value constructor" => Ok(Body::Values(self.rows(n)?)),
            "explicit table" => Ok(Body::Table(self.dotted(k[1])?, self.pos(k[1]))),
            _ if k.len() == 1 => self.body(k[0]),
            _ => self.no(n),
        }
    }
    fn rows(&self, n: u32) -> Res<Vec<Vec<Expr>>> {
        self.find(n, &["table row value expression", "contextually typed row value expression"], &["query expression"]).into_iter()
            .map(|r| self.expr(r).map(|e| match e.kind { ExprKind::Row(v) => v, _ => vec![e] })).collect()
    }
    fn select(&self, n: u32) -> Res<Select> {
        let mut s = Select { items: self.items(self.need(n, "select list")?)?, ..Select::default() };
        s.distinct = self.kid(n, "set quantifier").is_some_and(|q| self.has(q, "DISTINCT"));
        if let Some(d) = self.kid(n, "distinct on list") { s.distinct_on = self.parts(d).into_iter().map(|e| self.expr(e)).collect::<Res<_>>()? }
        let t = self.kid(n, "table expression").unwrap_or(n);
        if let Some(f) = self.kid(t, "from clause") { s.from = self.from_list(f)? }
        if let Some(w) = self.kid(t, "where clause") { s.filter = Some(self.expr(self.need(w, "search condition")?)?) }
        if let Some(h) = self.kid(t, "having clause") { s.having = Some(self.expr(self.need(h, "search condition")?)?) }
        if let Some(g) = self.kid(t, "group by clause") {
            if self.kid(g, "set quantifier").is_some_and(|q| self.has(q, "DISTINCT")) { return unsupported("GROUP BY DISTINCT") }
            s.group = Some(self.groups(self.need(g, "grouping element list")?)?);
        }
        if let Some(w) = self.kid(t, "window clause") {
            for d in self.find(w, &["window definition"], &[]) { s.windows.push((self.ident(self.need(d, "new window name")?)?, self.window(self.need(d, "window specification")?)?)) }
        }
        Ok(s)
    }
    fn items(&self, n: u32) -> Res<Vec<Item>> {
        if self.kid(n, "asterisk").is_some() { return Ok(vec![Item::Star(None, self.pos(n))]) }
        self.parts(n).into_iter().map(|s| {
            let k = self.kids(s)[0];
            if self.name(k) == "qualified asterisk" {
                if self.kid(k, "asterisked identifier chain").is_none() { return self.no(k) }
                return Ok(Item::Star(Some(self.idents(k)?.join(".")), self.pos(k)));
            }
            let e = self.expr(self.need(k, "value expression")?)?;
            Ok(Item::Expr(e, self.kid(k, "as clause").map(|a| self.idents(a).map(|v| v[0].clone())).transpose()?))
        }).collect()
    }
    fn groups(&self, n: u32) -> Res<Vec<Group>> {
        const G: Names = &["ordinary grouping set", "rollup list", "cube list", "grouping sets specification", "empty grouping set"];
        self.find(n, G, &[]).into_iter().map(|g| Ok(match self.name(g) {
            "ordinary grouping set" => Group::Exprs(self.group_set(g)?),
            "empty grouping set" => Group::Sets(vec![Group::Exprs(vec![])]),
            "grouping sets specification" => Group::Sets(self.groups(g)?),
            r => {
                let sets = self.find(g, &["ordinary grouping set"], &[]).into_iter().map(|g| self.group_set(g)).collect::<Res<_>>()?;
                if r == "rollup list" { Group::Rollup(sets) } else { Group::Cube(sets) }
            }
        })).collect()
    }
    fn group_set(&self, g: u32) -> Res<Vec<Expr>> {
        let v: Vec<Expr> = self.find(g, &["column reference", "value expression"], &[]).into_iter().map(|e| self.expr(e)).collect::<Res<_>>()?;
        Ok(match v.into_iter().collect::<Vec<_>>() { mut v if v.len() == 1 => match v.pop().unwrap() { Expr { kind: ExprKind::Row(r), .. } => r, e => vec![e] }, v => v })
    }
    pub fn order(&self, n: u32) -> Res<Vec<Order>> {
        self.find(n, &["sort specification"], &["query expression"]).into_iter().map(|s| Ok(Order {
            expr: self.expr(self.need(s, "sort key")?)?,
            desc: self.kid(s, "ordering specification").is_some_and(|o| self.has(o, "DESC")),
            nulls_first: self.kid(s, "null ordering").map(|o| self.has(o, "FIRST")),
        })).collect()
    }

    // ---- tables ----

    fn from_list(&self, n: u32) -> Res<Vec<From>> {
        let l = self.kid(n, "table reference list").unwrap();
        self.parts(l).into_iter().map(|r| self.from(r)).collect()
    }
    fn alias(&self, n: u32) -> Res<Alias> {
        let Some(c) = self.kid(n, "correlation or recognition") else { return Ok(Alias::default()) };
        if self.kid(c, "row pattern recognition clause and name").is_some() { return unsupported("MATCH_RECOGNIZE") }
        Ok(Alias { name: Some(self.ident(self.need(c, "correlation name")?)?), cols: self.list(self.kid(c, "parenthesized derived column list"))? })
    }
    fn from(&self, n: u32) -> Res<From> {
        let k = self.kids(n);
        match self.name(n) {
            "qualified join" | "natural join" | "cross join" => {
                let r: Vec<u32> = k.iter().copied().filter(|k| matches!(self.name(*k), "table reference" | "table factor")).collect();
                if r.len() != 2 { return self.no(n) }
                let jt = self.kid(n, "join type").map(|j| self.up(j)).unwrap_or_default();
                let kind = if jt.starts_with("LEFT") { JoinKind::Left } else if jt.starts_with("RIGHT") { JoinKind::Right } else if jt.starts_with("FULL") { JoinKind::Full } else { JoinKind::Inner };
                let on = match self.kid(n, "join specification").map(|j| self.kids(j)[0]) {
                    Some(j) if self.name(j) == "join condition" => On::Expr(self.expr(self.need(j, "search condition")?)?),
                    Some(j) => { if self.kid(j, "join correlation name").is_some() { return self.no(j) } On::Using(self.list(self.kid(j, "join column list"))?) }
                    None if self.name(n) == "natural join" => On::Natural,
                    None => On::None,
                };
                Ok(From::Join(Box::new(self.from(r[0])?), Box::new(self.from(r[1])?), kind, on))
            }
            "table factor" if self.kid(n, "sample clause").is_some() => unsupported("TABLESAMPLE"),
            "parenthesized joined table" => self.from(k[1]),
            "table primary" => {
                let f = k[0];
                if self.kid(n, "query system time period specification").is_some() { return unsupported("FOR SYSTEM_TIME") }
                match self.name(f) {
                    "table or query name" => Ok(From::Table(self.dotted(f)?, self.alias(n)?, self.pos(f))),
                    "derived table" | "lateral derived table" => Ok(From::Query(Box::new(self.query(f)?), self.alias(n)?, self.name(f) == "lateral derived table")),
                    "routine invocation" => self.call_table(f, self.alias(n)?),
                    "table function derived table" => { let r = self.one(f, &["routine invocation"], &[]); r.map_or_else(|| self.no(f), |r| self.call_table(r, self.alias(n)?)) }
                    "parenthesized joined table" => self.from(f),
                    _ => self.no(f),
                }
            }
            _ if k.len() == 1 => self.from(k[0]),
            _ => self.no(n),
        }
    }
    fn call_table(&self, r: u32, a: Alias) -> Res<From> {
        match self.expr(r)?.kind { ExprKind::Call(name, args) => Ok(From::Call(name, args, a, self.pos(r))), _ => self.no(r) }
    }

    // ---- types ----

    fn ty(&self, n: u32) -> Res<Type> {
        let k = self.kids(n);
        let num = |name: &str| self.one(n, &[name], &[]).map(|p| rules::int(self.text(p)).filter(|x| *x <= 10_000_000).map_or_else(|| err("22003", "length or precision out of range"), |x| Ok(x as u32))).transpose();
        let t = match self.name(n) {
            "character string type" => {
                let len = match num("character length")? { Some(l) => Some(l), None => num("character maximum length")? };
                let vary = self.has(n, "VARYING") || self.has(n, "VARCHAR");
                if self.kid(n, "character large object type").is_some() { Type::Text } else if vary { len.map_or(Type::Text, Type::Varchar) } else { Type::Char(len.unwrap_or(1)) }
            }
            "exact numeric type" => match self.words(n)[0].as_str() {
                "SMALLINT" => Type::SmallInt, "INT" | "INTEGER" => Type::Int, "BIGINT" => Type::BigInt,
                _ => match num("precision")? {
                    Some(p) if p > 38 => return unsupported("a precision above 38"),
                    p => Type::Numeric(p.map(|p| Ok::<_, Error>((p, num("scale")?.unwrap_or(0)))).transpose()?),
                },
            },
            "approximate numeric type" => match self.words(n)[0].as_str() { "REAL" => Type::Real, "FLOAT" if num("precision")?.is_some_and(|p| p < 25) => Type::Real, _ => Type::Double },
            "boolean type" => Type::Bool,
            "datetime type" => {
                if self.has(self.kid(n, "with or without time zone").unwrap_or(n), "WITH") { return unsupported("WITH TIME ZONE") }
                if num("time precision")?.or(num("timestamp precision")?).is_some_and(|p| p != 6) { return unsupported("a fractional-seconds precision") }
                match self.words(n)[0].as_str() { "DATE" => Type::Date, "TIME" => Type::Time, _ => Type::Timestamp }
            }
            "interval type" => Type::Interval,
            "path-resolved user-defined type name" | "domain name" => match self.up(n).as_str() {
                "TEXT" | "VARCHAR" => Type::Text, "INT4" => Type::Int, "INT8" => Type::BigInt, "INT2" => Type::SmallInt, "FLOAT8" => Type::Double, "FLOAT4" => Type::Real, "BOOL" => Type::Bool,
                "DATE" => Type::Date, "TIME" => Type::Time, "TIMESTAMP" => Type::Timestamp, "BIGINT" => Type::BigInt,
                x => return unsupported(format!("type {x}")).map_err(|e| e.at(self.pos(n))),
            },
            "cast target" | "data type" | "data type or domain name" | "predefined type" | "numeric type" if k.len() == 1 => return self.ty(k[0]),
            _ => return self.no(n),
        };
        Ok(t)
    }

    // ---- expressions ----

    fn boxed(&self, n: u32) -> Res<Box<Expr>> { self.expr(n).map(Box::new) }
    fn exprs(&self, v: Vec<u32>) -> Res<Vec<Expr>> { v.into_iter().map(|e| self.expr(e)).collect() }
    fn mk(&self, n: u32, kind: ExprKind) -> Expr { Expr { pos: self.pos(n), kind } }
    fn call(&self, n: u32, f: &str, args: Vec<Expr>) -> Expr { self.mk(n, ExprKind::Call(f.into(), args)) }
    /// Keywords that stand for a value: NULL, CURRENT_DATE, USER ...
    fn leaf(&self, n: u32) -> Res<Expr> {
        Ok(match self.up(n).as_str() {
            "NULL" => self.mk(n, ExprKind::Lit(Value::Null, Type::Unknown)),
            "DEFAULT" => self.mk(n, ExprKind::Default),
            "TRUE" => self.mk(n, ExprKind::Lit(Value::Bool(true), Type::Bool)),
            "FALSE" => self.mk(n, ExprKind::Lit(Value::Bool(false), Type::Bool)),
            "UNKNOWN" => self.mk(n, ExprKind::Lit(Value::Null, Type::Bool)),
            "ALL" => return self.no(n),
            w @ ("CURRENT_DATE" | "CURRENT_TIMESTAMP" | "LOCALTIMESTAMP" | "LOCALTIME" | "CURRENT_TIME" | "CURRENT_USER" | "SESSION_USER" | "USER" | "CURRENT_CATALOG" | "CURRENT_SCHEMA") => self.call(n, w, vec![]),
            _ => return self.no(n),
        })
    }
    fn string(&self, n: u32) -> Res<Expr> {
        let s = self.text(n);
        let v = match s.as_bytes()[0] {
            b'$' => { let e = s[1..].find('$').unwrap() + 2; s[e..s.len() - e].to_string() }
            b'e' | b'E' => unescape(&s[1..])?,
            _ => rules::string_value(s).0,
        };
        Ok(self.mk(n, ExprKind::Lit(Value::str(v), Type::Unknown)))
    }

    pub fn expr(&self, n: u32) -> Res<Expr> {
        use ExprKind::*;
        let k = self.kids(n);
        let parts = || self.parts(n);
        let e = match self.name(n) {
            // literals
            "unsigned numeric literal" | "unsigned integer" | "exact numeric literal" => {
                let t = self.text(n);
                match rules::int(t).filter(|_| !t.contains('.')) {
                    Some(i) if i <= i32::MAX as u128 => Lit(Value::Int(i as i64), Type::Int),
                    Some(i) if i <= i64::MAX as u128 => Lit(Value::Int(i as i64), Type::BigInt),
                    _ => {
                        let Some(d) = Dec::parse(t) else { return err("22003", "numeric literal has more than 38 digits").map_err(|e| e.at(self.pos(n))) };
                        // ANSI: an exponent makes a literal approximate
                        if t.contains(['e', 'E']) { Lit(Value::Dbl(d.f64()), Type::Double) } else { Lit(Value::num(d), Type::Numeric(None)) }
                    }
                }
            }
            "character string literal" | "national character string literal" => return self.string(n),
            "Unicode character string literal" => {
                let s = self.text(n);
                let cut = s.to_uppercase().rfind("UESCAPE").unwrap_or(s.len());
                let v = rules::escape_char(&s[cut..]).and_then(|c| rules::unicode(&rules::string_value(&s[..cut]).0, c)).or_else(|m| err("22025", m))?;
                Lit(Value::str(v), Type::Unknown)
            }
            "binary string literal" => return self.no(n),
            "boolean literal" => return self.leaf(n),
            "date literal" | "time literal" | "timestamp literal" | "typed literal" => {
                let t = match self.name(n) { "date literal" => Type::Date, "time literal" => Type::Time, "timestamp literal" => Type::Timestamp,
                    _ => match self.up(k[0]).as_str() { "INT4" => Type::Int, "INT8" => Type::BigInt, "BOOL" => Type::Bool, "TEXT" => Type::Text, "FLOAT8" => Type::Double, x => return unsupported(format!("type {x}")) } };
                let s = self.text(k[1]);
                Lit(cast(Value::str(s.trim_matches('\'')), Type::Text, t, super::value::Cast::Explicit).map_err(|e| e.at(self.pos(n)))?, t)
            }
            "interval literal" => {
                let s = self.kids(n).iter().copied().find(|k| matches!(self.name(*k), "interval string" | "character string literal")).unwrap();
                let v = self.text(s).trim_matches('\'').to_string();
                let v = match self.kid(n, "interval qualifier") { Some(q) => interval_text(&v, &self.up(q)), None => v };
                let Some(mut i) = parse_interval(&v) else { return err("22007", format!("invalid INTERVAL value: {}", self.text(s))).map_err(|e| e.at(self.pos(s))) };
                if self.kid(n, "sign").is_some_and(|s| self.text(s) == "-") { i = i.neg() }
                Lit(Value::iv(i), Type::Interval)
            }
            "dynamic parameter specification" => match self.args.iter().find(|a| a.0 == self.pos(n)) { Some(a) => Arg(a.1), None => return self.no(n) },
            "null specification" | "default specification" | "current date value function" => return self.leaf(n),
            "current timestamp value function" | "current local timestamp value function" | "current time value function" | "current local time value function" if k.len() == 1 => return self.leaf(n),
            // names
            "column reference" | "basic identifier chain" | "identifier chain" | "field reference" | "SQL parameter reference" => Column(self.idents(n)?),
            // operators
            "boolean value expression" | "boolean term" if k.len() == 3 => {
                let (a, b) = (self.boxed(k[0])?, self.boxed(k[2])?);
                if self.name(n) == "boolean term" { And(a, b) } else { Or(a, b) }
            }
            "boolean factor" if k.len() == 2 => Not(self.boxed(k[1])?),
            "boolean test" if k.len() > 1 => {
                let t = match self.up(*k.last().unwrap()).as_str() { "TRUE" => Some(true), "FALSE" => Some(false), _ => None };
                return Ok(self.negate(n, self.has(n, "NOT"), IsTruth(self.boxed(k[0])?, t)));
            }
            "numeric value expression" | "term" | "power" | "concatenation" | "binary concatenation" | "datetime value expression" | "interval value expression" | "interval term" if k.len() == 3 => {
                let op = match self.text(k[1]) { "+" => Op::Add, "-" => Op::Sub, "*" => Op::Mul, "/" => Op::Div, "%" => Op::Mod, "^" => Op::Pow, "||" => Op::Concat, _ => return self.no(n) };
                return Ok(Expr { pos: self.pos(k[1]), kind: Bin(op, self.boxed(k[0])?, self.boxed(k[2])?) });
            }
            "factor" | "interval factor" if k.len() == 2 => { let e = self.boxed(k[1])?; if self.text(k[0]) == "-" { Neg(e) } else { return Ok(*e) } }
            "comparison predicate" => {
                let p = k[1];
                return Ok(Expr { pos: self.pos(p), kind: Bin(self.comp(self.need(p, "comp op")?), self.boxed(k[0])?, self.boxed(self.kids(p)[1])?) });
            }
            "null predicate" | "between predicate" | "in predicate" | "character like predicate" | "similar predicate" | "distinct predicate" | "quantified comparison predicate" => return self.part2(self.expr(k[0])?, k[1]),
            "ilike predicate" => return self.part2(self.expr(k[0])?, n),
            "exists predicate" => Exists(Box::new(self.query(n)?)),
            // rows, subqueries, grouping
            "explicit row value constructor" | "contextually typed row value constructor" if k.len() > 1 => {
                let v: Vec<Expr> = self.find(n, &["row value constructor element", "contextually typed row value constructor element", "contextually typed value specification"], QUERY).into_iter().map(|e| self.expr(e)).collect::<Res<_>>()?;
                if v.len() == 1 && !self.has(n, "ROW") { return Ok(v.into_iter().next().unwrap()) }
                Row(v)
            }
            "scalar subquery" | "row subquery" => Scalar(Box::new(self.query(n)?)),
            "parenthesized value expression" | "parenthesized boolean value expression" => return self.expr(k[1]),
            // CASE
            "searched case" | "simple case" => {
                let els = match self.kid(n, "else clause") { Some(e) => Some(self.boxed(self.need(e, "result")?)?), None => None };
                let operand = self.kid(n, "case operand").map(|o| self.expr(o)).transpose()?;
                let mut whens = vec![];
                for w in self.kids(n).iter().copied().filter(|w| self.name(*w).ends_with("when clause")) {
                    let then = self.expr(self.need(w, "result")?)?;
                    let cond = match &operand {
                        None => self.expr(self.need(w, "search condition")?)?,
                        Some(o) => {
                            let mut c: Option<Expr> = None;
                            for x in self.parts(self.need(w, "when operand list")?) {
                                let x = self.kids(x)[0];
                                let t = if self.name(x).ends_with("part 2") { self.part2(o.clone(), x)? } else { self.mk(x, Bin(Op::Eq, Box::new(o.clone()), self.boxed(x)?)) };
                                c = Some(match c { None => t, Some(c) => self.mk(x, Or(Box::new(c), Box::new(t))) });
                            }
                            c.unwrap()
                        }
                    };
                    whens.push((cond, then));
                }
                Case(whens, els)
            }
            "result" if self.is_tok(k[0]) => return self.leaf(n),
            "case abbreviation" => Call(self.words(n)[0].clone(), self.exprs(parts())?),
            // casts
            "cast specification" => {
                if self.kid(n, "cast template").is_some() { return unsupported("CAST ... FORMAT") }
                Cast(self.boxed(self.need(n, "cast operand")?)?, self.ty(self.need(n, "cast target")?)?)
            }
            "type cast" => Cast(self.boxed(k[0])?, self.ty(self.need(n, "data type")?)?),
            // functions with their own syntax
            "regular character substring function" | "character substring function" if k.len() > 1 => {
                if self.kid(n, "char length units").is_some() { return self.no(n) }
                Call("SUBSTRING".into(), self.exprs(parts())?)
            }
            "single-character trim function" => {
                let o = self.need(n, "trim operands")?;
                let spec = self.kid(o, "trim specification").map(|s| self.up(s)).unwrap_or("BOTH".into());
                let mut a = vec![self.expr(self.need(o, "trim source")?)?];
                if let Some(c) = self.kid(o, "trim character") { a.push(self.expr(c)?) }
                Call(match spec.as_str() { "LEADING" => "LTRIM", "TRAILING" => "RTRIM", _ => "BTRIM" }.into(), a)
            }
            "extract expression" => {
                let f = self.up(self.need(n, "extract field")?);
                Call("EXTRACT".into(), vec![self.mk(n, Lit(Value::str(f), Type::Text)), self.expr(self.need(n, "extract source")?)?])
            }
            "character position expression" => {
                if self.kid(n, "char length units").is_some() { return self.no(n) }
                Call("POSITION".into(), self.exprs(parts())?)
            }
            "character overlay function" => Call("OVERLAY".into(), self.exprs(parts())?),
            "character length expression" => Call("CHAR_LENGTH".into(), self.exprs(vec![parts()[0]])?),
            "routine invocation" => {
                let name = self.idents(self.need(n, "routine name")?)?.join(".");
                let mut args = vec![];
                for a in parts().into_iter().skip(1).flat_map(|l| self.parts(l)) {
                    let a = self.kids(a)[0];
                    if self.name(a) == "table argument" || self.name(a) == "named argument specification" { return self.no(a) }
                    args.push(self.expr(a)?);
                }
                if super::func::is_agg(&name) { Agg(Box::new(self::Agg { name, args, distinct: false, filter: None, order: vec![] })) } else { Call(name, args) }
            }
            // aggregates and windows
            "aggregate function" => {
                let mut a = if self.has(n, "COUNT") { self::Agg { name: "COUNT".into(), args: vec![], distinct: false, filter: None, order: vec![] } } else {
                    match self.expr(k[0])?.kind { Agg(a) => *a, _ => return self.no(k[0]) }
                };
                if let Some(f) = self.kid(n, "filter clause") { a.filter = Some(self.expr(self.need(f, "search condition")?)?) }
                Agg(Box::new(a))
            }
            "general set function" | "binary set function" => {
                let p = parts();
                let distinct = self.kid(n, "set quantifier").is_some_and(|q| self.has(q, "DISTINCT"));
                let args = self.exprs(p.into_iter().skip(1).filter(|p| self.name(*p) != "set quantifier").collect())?;
                Agg(Box::new(self::Agg { name: self.up(k[0]), args, distinct, filter: None, order: vec![] }))
            }
            "listagg set function" => {
                if self.kid(n, "listagg overflow clause").is_some_and(|o| self.has(self.need(o, "overflow behavior").unwrap(), "TRUNCATE")) { return unsupported("ON OVERFLOW TRUNCATE") }
                Agg(Box::new(self::Agg {
                    name: "STRING_AGG".into(), distinct: self.kid(n, "set quantifier").is_some_and(|q| self.has(q, "DISTINCT")), filter: None,
                    args: vec![self.expr(self.need(n, "character value expression")?)?, self.expr(self.need(n, "listagg separator")?)?],
                    order: self.order(self.need(n, "within group specification")?)?,
                }))
            }
            "ordered aggregate" => {
                let args = self.exprs(self.kids(n).iter().copied().filter(|k| self.name(*k) == "value expression").collect())?;
                let order = if self.has(n, "ORDER") { self.order(n)? } else { vec![] };
                Agg(Box::new(self::Agg { name: self.idents(k[0])?.join("."), args, distinct: self.has(n, "DISTINCT") || self.kid(n, "set quantifier").is_some_and(|q| self.has(q, "DISTINCT")), filter: None, order }))
            }
            "grouping operation" => Grouping(self.exprs(parts())?),
            "window function" => {
                let f = self.need(n, "window function type")?;
                let w = self.kids(self.need(n, "window name or specification")?)[0];
                let spec = if self.name(w) == "window name" { self::Window { base: Some(self.ident(w)?), ..<self::Window as std::default::Default>::default() } } else { self.window(w)? };
                let func = if self.is_tok(self.kids(f)[0]) || self.name(self.kids(f)[0]) == "rank function type" { self.call(f, &self.up(self.kids(f)[0]), vec![]) } else { self.expr(self.kids(f)[0])? };
                Window(Box::new(func), Box::new(spec))
            }
            "ntile function" => Call("NTILE".into(), self.exprs(parts())?),
            "lead or lag function" | "first or last value function" | "nth value function" => {
                if self.kid(n, "window function null treatment").is_some_and(|t| self.has(t, "IGNORE")) { return unsupported("IGNORE NULLS") }
                if self.kid(n, "from first or last").is_some_and(|t| self.has(t, "LAST")) { return unsupported("FROM LAST") }
                let nth = self.name(n) == "nth value function";
                let skip = !nth as usize;
                let name = if nth { "NTH_VALUE".into() } else { self.up(k[0]) };
                let args = parts().into_iter().skip(skip).filter(|p| !matches!(self.name(*p), "window function null treatment" | "from first or last")).collect();
                Call(name, self.exprs(args)?)
            }
            "greatest or least function" => Call(self.up(k[0]), self.exprs(parts().into_iter().skip(1).collect())?),
            // NAME ( a, b ) in ISO's own function productions
            _ if k.len() > 2 && self.is_tok(k[0]) && self.name(k[1]) == "left paren" => {
                if k.iter().skip(1).any(|k| self.is_tok(*k)) { return self.no(n) }
                Call(self.up(k[0]), self.exprs(parts())?)
            }
            "fold" => Call(self.up(k[0]), self.exprs(parts())?),
            _ if k.len() == 1 && !self.is_tok(k[0]) => return self.expr(k[0]),
            _ if k.len() == 1 => return self.leaf(n),
            "pad operands" => return self.no(n),
            _ => return self.no(n),
        };
        Ok(self.mk(n, e))
    }
    fn negate(&self, n: u32, not: bool, k: ExprKind) -> Expr {
        let e = self.mk(n, k);
        if not { self.mk(n, ExprKind::Not(Box::new(e))) } else { e }
    }
    fn comp(&self, n: u32) -> Op { match self.text(n) { "=" => Op::Eq, "<>" | "!=" => Op::Ne, "<" => Op::Lt, "<=" => Op::Le, ">" => Op::Gt, _ => Op::Ge } }
    /// `<x> IS NULL`, `<x> BETWEEN ...`: the second half of a predicate.
    fn part2(&self, x: Expr, p: u32) -> Res<Expr> {
        use ExprKind::*;
        let not = self.has(p, "NOT");
        let k = self.kids(p);
        let parts = self.parts(p);
        let x = Box::new(x);
        let e = match self.name(p) {
            "comparison predicate part 2" => return Ok(self.mk(p, Bin(self.comp(k[0]), x, self.boxed(k[1])?))),
            "null predicate part 2" => {
                // a row IS NOT NULL when every column is, which is not the negation of IS NULL
                if let (Row(v), true) = (&x.kind, not) {
                    let mut it = v.iter().map(|e| self.mk(p, Not(Box::new(self.mk(p, IsNull(Box::new(e.clone())))))));
                    let first = it.next().unwrap();
                    return Ok(it.fold(first, |a, b| self.mk(p, And(Box::new(a), Box::new(b)))));
                }
                IsNull(x)
            }
            "distinct predicate part 2" => { let y = self.boxed(*k.last().unwrap())?; if not { return Ok(self.mk(p, Not(Box::new(self.mk(p, Distinct(x, y)))))) } Distinct(x, y) }
            "between predicate part 2" => {
                let (lo, hi) = (self.expr(parts[0])?, self.expr(parts[1])?);
                let range = |lo: &Expr, hi: &Expr| self.mk(p, And(Box::new(self.mk(p, Bin(Op::Ge, x.clone(), Box::new(lo.clone())))), Box::new(self.mk(p, Bin(Op::Le, x.clone(), Box::new(hi.clone()))))));
                if self.has(p, "SYMMETRIC") { Or(Box::new(range(&lo, &hi)), Box::new(range(&hi, &lo))) } else { range(&lo, &hi).kind }
            }
            "in predicate part 2" => {
                let v = self.need(p, "in predicate value")?;
                match self.kid(v, "table subquery") {
                    Some(q) => Quantified(x, Op::Eq, false, Box::new(self.query(q)?)),
                    None => InList(x, self.exprs(self.parts(self.need(v, "in value list")?))?),
                }
            }
            "quantified comparison predicate part 2" => {
                let all = self.up(self.need(p, "quantifier")?) == "ALL";
                Quantified(x, self.comp(self.need(p, "comp op")?), all, Box::new(self.query(self.need(p, "table subquery")?)?))
            }
            "character like predicate part 2" | "ilike predicate" => {
                let mut a = vec![*x, self.expr(self.need(p, "character pattern")?)?];
                if let Some(e) = self.kid(p, "escape character") { a.push(self.expr(e)?) }
                Call(if self.name(p) == "ilike predicate" { "ILIKE" } else { "LIKE" }.into(), a)
            }
            _ => return self.no(p),
        };
        Ok(self.negate(p, not, e))
    }
    fn window(&self, n: u32) -> Res<Window> {
        let mut w = Window::default();
        let Some(d) = self.one(n, &["window specification details"], &[]) else { return Ok(w) };
        w.base = self.kid(d, "existing window name").map(|b| self.ident(b)).transpose()?;
        if let Some(p) = self.kid(d, "window partition clause") { w.partition = self.exprs(self.find(p, &["window partition column reference"], &[]))? }
        if let Some(o) = self.kid(d, "window order clause") { w.order = self.order(o)? }
        if let Some(f) = self.kid(d, "window frame clause") {
            if self.kid(f, "row pattern measures").is_some() || self.kid(f, "row pattern common syntax").is_some() { return unsupported("row pattern windows") }
            let unit = match self.up(self.need(f, "window frame units")?).as_str() { "ROWS" => Unit::Rows, "RANGE" => Unit::Range, _ => Unit::Groups };
            let e = self.need(f, "window frame extent")?;
            let b = self.find(e, &["window frame start", "window frame bound"], &[]);
            let from = self.bound(b[0])?;
            let to = b.get(1).map_or(Ok(Bound::Current), |b| self.bound(*b))?;
            let exclude = match self.kid(f, "window frame exclusion").map(|x| self.up(x)).as_deref() { Some("EXCLUDE CURRENT ROW") => Exclude::Current, Some("EXCLUDE GROUP") => Exclude::Group, Some("EXCLUDE TIES") => Exclude::Ties, _ => Exclude::None };
            w.frame = Some(Frame { unit, from, to, exclude });
        }
        Ok(w)
    }
    fn bound(&self, n: u32) -> Res<Bound> {
        let t = self.up(n);
        if t == "CURRENT ROW" { return Ok(Bound::Current) }
        let pre = t.ends_with("PRECEDING");
        if t.starts_with("UNBOUNDED") { return Ok(if pre { Bound::Start } else { Bound::End }) }
        let v = self.expr(self.one(n, &["unsigned value specification"], &[]).unwrap())?;
        Ok(if pre { Bound::Preceding(v) } else { Bound::Following(v) })
    }
}

pub fn lit(v: Value, t: Type) -> Expr { Expr { pos: 0, kind: ExprKind::Lit(v, t) } }
pub fn plain(body: Body) -> Query { Query { with: vec![], recursive: false, body, order: vec![], limit: None, offset: None, ties: false } }

/// E'...' escapes.
fn unescape(s: &str) -> Res<String> {
    let v = s[1..s.len() - 1].replace("''", "'");
    let (mut o, mut it) = (String::new(), v.chars().peekable());
    while let Some(c) = it.next() {
        if c != '\\' { o.push(c); continue }
        let hex = |it: &mut std::iter::Peekable<std::str::Chars>, n: usize| { let mut h = String::new(); while h.len() < n && it.peek().is_some_and(|c| c.is_ascii_hexdigit()) { h.push(it.next().unwrap()) } h };
        let code = match it.next() {
            Some('n') => { o.push('\n'); continue } Some('t') => { o.push('\t'); continue } Some('r') => { o.push('\r'); continue }
            Some('b') => { o.push('\u{8}'); continue } Some('f') => { o.push('\u{c}'); continue }
            Some('x') => hex(&mut it, 2), Some('u') => hex(&mut it, 4), Some('U') => hex(&mut it, 8),
            Some(c) => { o.push(c); continue }
            None => return err("22025", "string ends with a backslash"),
        };
        match u32::from_str_radix(&code, 16).ok().and_then(char::from_u32) { Some(c) => o.push(c), None => return err("22025", "invalid Unicode escape") }
    }
    Ok(o)
}

/// `'1-6' YEAR TO MONTH` to the free form that `parse_interval` reads.
fn interval_text(v: &str, q: &str) -> String {
    const F: [&str; 6] = ["YEAR", "MONTH", "DAY", "HOUR", "MINUTE", "SECOND"];
    let first = q.split(|c: char| !c.is_ascii_alphabetic()).find_map(|w| F.iter().position(|x| *x == w)).unwrap_or(5);
    let (neg, v) = match v.strip_prefix('-') { Some(r) => ("-", r), None => ("", v.trim_start_matches('+')) };
    v.split(['-', ' ', ':']).enumerate().map(|(i, x)| format!("{neg}{x} {}", F[(first + i).min(5)].to_lowercase())).collect::<Vec<_>>().join(" ")
}
