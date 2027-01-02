//! Reads SQLite's dialect.
use crate::stack;
use super::ast::*;
use crate::sqlite::Cell;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub struct Bad { pub message: String, pub at: usize }
impl Bad {
    /// It should be read where there is more room, with `stack::big`.
    fn steep() -> Bad { Bad { message: String::new(), at: usize::MAX } }
    pub fn is_steep(&self) -> bool { self.at == usize::MAX }
}
/// Could it take a lot of recursion? That is, many brackets in each other, or much without a comma.
fn steep(v: &[Tok]) -> bool {
    let (mut nest, mut run, mut of) = (0u32, 0u32, 0u32);
    v.iter().any(|t| {
        match &t.t { T::Sym("(") => { nest += 1; run += 1 } T::Sym(")") => nest = nest.saturating_sub(1), T::Sym(",") => { run = 0; of += (of > 0) as u32 } T::Word(w) => { run += 1; if of > 0 && w.eq_ignore_ascii_case("JOIN") { of += 1 } if w.eq_ignore_ascii_case("FROM") { of = 1 } if w.len() == 4 && w.eq_ignore_ascii_case("CASE") { nest += 1 } else if w.len() == 3 && w.eq_ignore_ascii_case("END") { nest = nest.saturating_sub(1) } } _ => run += 1 }
        // or many tables in one FROM
        nest > 24 || run > 200 || of > 64
    })
}
/// With a minus before it, is this the least integer there is?
fn least(s: &str) -> bool { s.bytes().filter(|c| *c != b'_').skip_while(|c| *c == b'0').eq(*b"9223372036854775808") }
/// How high an expression is.
fn height(e: &Expr) -> usize {
    let sel = |q: &Select| -> usize {
        let core = |c: &Core| match c { Core::Values(v) => v.iter().flatten().map(height).max().unwrap_or(0), Core::Query(q) => q.cols.iter().filter_map(|o| if let Out::Expr(e, _) = o { Some(height(e)) } else { None }).chain(q.filter.iter().chain(&q.having).chain(&q.group).map(height)).max().unwrap_or(0) };
        core(&q.first).max(q.rest.iter().map(|c| core(&c.1)).max().unwrap_or(0))
    };
    let all = |v: &[Expr]| v.iter().map(height).max().unwrap_or(0);
    1 + match &e.k {
        Ex::Lit(_) | Ex::Id(..) | Ex::Bind(_) => 0,
        Ex::Un(_, a) | Ex::Collate(a, _) | Ex::Cast(a, _) | Ex::Null(_, a) => height(a),
        Ex::Bin(_, a, b) => height(a).max(height(b)),
        Ex::Like(_, _, a, b, c) => height(a).max(height(b)).max(c.as_ref().map_or(0, |c| height(c))),
        Ex::Between(_, a, b, c) => height(a).max(height(b)).max(height(c)),
        Ex::In(_, a, s) => height(a).max(match s { Set::List(v) => all(v), Set::Query(q) => sel(q), Set::Table(..) => 0 }),
        Ex::Case(a, v, b) => a.iter().chain(b).map(|e| height(e)).chain(v.iter().map(|(a, b)| height(a).max(height(b)))).max().unwrap_or(0),
        Ex::Call(c) => all(&c.args),
        Ex::Sub(q) | Ex::Exists(q) => sel(q),
        Ex::Row(v) => all(v),
        Ex::Raise(_, a) => a.as_ref().map_or(0, |a| height(a)),
    }
}
type Res<T> = Result<T, Bad>;

#[derive(Clone, Debug, PartialEq)]
enum T { Word(String), /** a name in quotes, and whether those were double quotes */ Quoted(String, bool), Str(String), Blob(Vec<u8>), Int(i64), Real(f64), Var(String), Sym(&'static str), End }
#[derive(Clone, Debug)]
struct Tok { t: T, a: usize, b: usize }

/// Words that cannot be names.
const RESERVED: &[&str] = &["ADD", "ALL", "ALTER", "AND", "AS", "AUTOINCREMENT", "BETWEEN", "CASE", "CHECK", "COLLATE", "COMMIT", "CONSTRAINT", "CREATE", "DEFAULT", "DEFERRABLE", "DELETE", "DISTINCT", "DROP", "ELSE", "ESCAPE", "EXCEPT", "EXISTS", "FOREIGN", "FROM", "GROUP", "HAVING", "IN", "INDEX", "INSERT", "INTERSECT", "INTO", "IS", "ISNULL", "JOIN", "LIMIT", "NOT", "NOTHING", "NOTNULL", "NULL", "ON", "OR", "ORDER", "PRIMARY", "REFERENCES", "RETURNING", "SELECT", "SET", "TABLE", "THEN", "TO", "TRANSACTION", "UNION", "UNIQUE", "UPDATE", "USING", "VALUES", "WHEN", "WHERE"];
/// Every word that means something to SQLite; a name that is one goes in quotes when SQLite writes it.
pub const WORDS: &[&str] = &["ABORT", "ACTION", "ADD", "AFTER", "ALL", "ALTER", "ALWAYS", "ANALYZE", "AND", "AS", "ASC", "ATTACH", "AUTOINCREMENT", "BEFORE", "BEGIN", "BETWEEN", "BY", "CASCADE", "CASE", "CAST", "CHECK", "COLLATE", "COLUMN", "COMMIT", "CONFLICT", "CONSTRAINT", "CREATE", "CROSS", "CURRENT", "CURRENT_DATE", "CURRENT_TIME", "CURRENT_TIMESTAMP", "DATABASE", "DEFAULT", "DEFERRABLE", "DEFERRED", "DELETE", "DESC", "DETACH", "DISTINCT", "DO", "DROP", "EACH", "ELSE", "END", "ESCAPE", "EXCEPT", "EXCLUDE", "EXCLUSIVE", "EXISTS", "EXPLAIN", "FAIL", "FILTER", "FIRST", "FOLLOWING", "FOR", "FOREIGN", "FROM", "FULL", "GENERATED", "GLOB", "GROUP", "GROUPS", "HAVING", "IF", "IGNORE", "IMMEDIATE", "IN", "INDEX", "INDEXED", "INITIALLY", "INNER", "INSERT", "INSTEAD", "INTERSECT", "INTO", "IS", "ISNULL", "JOIN", "KEY", "LAST", "LEFT", "LIKE", "LIMIT", "MATCH", "MATERIALIZED", "NATURAL", "NO", "NOT", "NOTHING", "NOTNULL", "NULL", "NULLS", "OF", "OFFSET", "ON", "OR", "ORDER", "OTHERS", "OUTER", "OVER", "PARTITION", "PLAN", "PRAGMA", "PRECEDING", "PRIMARY", "QUERY", "RAISE", "RANGE", "RECURSIVE", "REFERENCES", "REGEXP", "REINDEX", "RELEASE", "RENAME", "REPLACE", "RESTRICT", "RETURNING", "RIGHT", "ROLLBACK", "ROW", "ROWS", "SAVEPOINT", "SELECT", "SET", "STORED", "TABLE", "TEMP", "TEMPORARY", "THEN", "TIES", "TO", "TRANSACTION", "TRIGGER", "UNBOUNDED", "UNION", "UNIQUE", "UPDATE", "USING", "VACUUM", "VALUES", "VIEW", "VIRTUAL", "WHEN", "WHERE", "WINDOW", "WITH", "WITHIN", "WITHOUT"];
const JOINS: &[&str] = &["CROSS", "FULL", "INNER", "LEFT", "NATURAL", "OUTER", "RIGHT"];
const SYMS: &[&str] = &["->>", "->", "||", "<<", ">>", "<=", ">=", "<>", "==", "!=", "(", ")", ",", ";", ".", "+", "-", "*", "/", "%", "&", "|", "~", "<", ">", "="];

fn ident(c: char) -> bool { c.is_ascii_alphanumeric() || c == '_' || c == '$' || !c.is_ascii() }
fn lex(s: &str, start: usize) -> Res<Vec<Tok>> {
    let b = s.as_bytes();
    let (mut i, mut out) = (start, vec![]);
    let bad = |at: usize, end: usize| Bad { message: format!("unrecognized token: \"{}\"", &s[at..end]), at };
    while i < b.len() {
        let (a, c) = (i, s[i..].chars().next().expect("in range"));
        // what calls SQLite hands over a C string
        if c == '\0' { break }
        if c.is_ascii_whitespace() || c == '\u{feff}' || c == '\x0b' { i += c.len_utf8(); continue }
        if s[i..].starts_with("--") { i += s[i..].find('\n').unwrap_or(b.len() - i); continue }
        if s[i..].starts_with("/*") { i += s[i + 2..].find("*/").map_or(b.len() - i, |k| k + 4); continue }
        let run = |from: usize| s[from..].find(|c| !ident(c)).map_or(b.len(), |k| from + k);
        let t = match c {
            'x' | 'X' if b.get(i + 1) == Some(&b'\'') => {
                let e = s[i + 2..].find('\'').map(|k| i + 2 + k).ok_or_else(|| bad(a, b.len()))?;
                let h = &b[i + 2..e];
                i = e + 1;
                if h.len() % 2 > 0 || !h.iter().all(u8::is_ascii_hexdigit) { return Err(bad(a, i)) }
                let d = |c: u8| (c as char).to_digit(16).expect("hex") as u8;
                T::Blob(h.chunks(2).map(|c| d(c[0]) << 4 | d(c[1])).collect())
            }
            '\'' | '"' | '`' | '[' => {
                let close = if c == '[' { ']' } else { c };
                let (mut t, mut j) = (String::new(), i + 1);
                loop {
                    let Some(k) = s[j..].find(close) else { return Err(bad(a, b.len())) };
                    t.push_str(&s[j..j + k]);
                    j += k + 1;
                    if c != '[' && s[j..].starts_with(close) { t.push(close); j += 1 } else { break }
                }
                i = j;
                if c == '\'' { T::Str(t) } else { T::Quoted(t, c == '"') }
            }
            '0'..='9' | '.' if c != '.' || b.get(i + 1).is_some_and(u8::is_ascii_digit) => {
                if c == '0' && matches!(b.get(i + 1), Some(b'x' | b'X')) && b.get(i + 2).is_some_and(u8::is_ascii_hexdigit) {
                    i = run(i + 2);
                    let d: String = s[a + 2..i].chars().filter(|c| *c != '_').collect();
                    if !d.chars().all(|c| c.is_ascii_hexdigit()) { return Err(bad(a, i)) }
                    T::Int(u64::from_str_radix(d.trim_start_matches('0'), 16).or_else(|e| if d.trim_start_matches('0').is_empty() { Ok(0) } else { Err(e) }).map_err(|_| Bad { message: format!("hex literal too big: {}", &s[a..i]), at: a })? as i64)
                } else {
                    let digits = |mut i: usize| { while b.get(i).is_some_and(u8::is_ascii_digit) || (b.get(i) == Some(&b'_') && i > a && b[i - 1].is_ascii_digit() && b.get(i + 1).is_some_and(u8::is_ascii_digit)) { i += 1 } i };
                    let mut real = false;
                    i = digits(i);
                    if b.get(i) == Some(&b'.') { real = true; i = digits(i + 1) }
                    if matches!(b.get(i), Some(b'e' | b'E')) {
                        let k = i + 1 + matches!(b.get(i + 1), Some(b'+' | b'-')) as usize;
                        if b.get(k).is_some_and(u8::is_ascii_digit) { real = true; i = digits(k) }
                    }
                    if run(i) > i { return Err(bad(a, run(i))) }
                    let t = s[a..i].replace('_', "");
                    match t.parse::<i64>() { Ok(n) if !real => T::Int(n), _ => T::Real(t.parse().map_err(|_| bad(a, i))?) }
                }
            }
            '?' => { i += 1; while b.get(i).is_some_and(u8::is_ascii_digit) { i += 1 } T::Var(s[a..i].into()) }
            ':' | '@' | '$' | '#' if run(i + 1) > i + 1 => { i = run(i + 1); while s[i..].starts_with("::") { i = run(i + 2) } T::Var(s[a..i].into()) }
            c if ident(c) && c != '$' => { i = run(i); T::Word(s[a..i].into()) }
            _ => match SYMS.iter().find(|x| s[i..].starts_with(**x)) { Some(x) => { i += x.len(); T::Sym(x) } None => return Err(bad(a, a + c.len_utf8())) },
        };
        let semi = t == T::Sym(";");
        out.push(Tok { t, a, b: i });
        // a statement ends here, except inside a trigger
        if semi && !open_trigger(&out) { break }
    }
    out.push(Tok { t: T::End, a: b.len(), b: b.len() });
    Ok(out)
}
fn open_trigger(v: &[Tok]) -> bool {
    let w = |i: usize| match v.get(i).map(|t| &t.t) { Some(T::Word(w)) => w.to_ascii_uppercase(), _ => String::new() };
    let mut i = 0;
    if w(0) == "EXPLAIN" { i = if w(1) == "QUERY" { 3 } else { 1 } }
    if w(i) != "CREATE" { return false }
    i += 1;
    if matches!(&w(i)[..], "TEMP" | "TEMPORARY") { i += 1 }
    w(i) == "TRIGGER" && !(v.len() > 2 && w(v.len() - 2) == "END" && matches!(v[v.len() - 3].t, T::Sym(";")))
}

/// What a statement's `?` and named parameters are called, by number from 1.
pub type Names = Vec<Option<String>>;
pub struct Parsed { pub stmt: Option<Stmt>, pub end: usize, pub names: Names }

/// Reads the statement at `start`; there is none if only space and comments are left.
pub fn statement(s: &str, start: usize) -> Res<Parsed> {
    let v = lex(s, start)?;
    if !stack::is_big() && steep(&v) { return Err(Bad::steep()) }
    let mut p = P { s, v, i: 0, names: vec![], depth: 0, inside: false };
    if p.eat(";") { return Ok(Parsed { stmt: None, end: p.v[0].b, names: vec![] }) }
    if p.v[0].t == T::End { return Ok(Parsed { stmt: None, end: s.len(), names: vec![] }) }
    let stmt = p.stmt()?;
    let end = p.v[p.i].b;
    if !p.eat(";") && p.v[p.i].t != T::End { return Err(p.unexpected()) }
    Ok(Parsed { stmt: Some(stmt), end, names: p.names })
}
/// Reads one expression, such as a DEFAULT or a CHECK on its own.
pub fn expression(s: &str) -> Res<Expr> { let v = lex(s, 0)?; if !stack::is_big() && steep(&v) { return Err(Bad::steep()) } let mut p = P { s, v, i: 0, names: vec![], depth: 0, inside: false }; let e = p.expr()?; if p.v[p.i].t != T::End { return Err(p.unexpected()) } Ok(e) }

struct P<'a> { s: &'a str, v: Vec<Tok>, i: usize, names: Names, depth: usize, inside: bool }
impl P<'_> {
    fn unexpected(&self) -> Bad {
        let t = &self.v[self.i];
        Bad { message: if t.t == T::End { "incomplete input".into() } else { format!("near \"{}\": syntax error", &self.s[t.a..t.b]) }, at: t.a }
    }
    fn word(&self, i: usize, w: &str) -> bool { matches!(self.v.get(self.i + i).map(|t| &t.t), Some(T::Word(x)) if x.eq_ignore_ascii_case(w)) }
    fn sym(&self, i: usize, w: &str) -> bool { matches!(self.v.get(self.i + i).map(|t| &t.t), Some(T::Sym(x)) if *x == w) }
    fn is(&self, w: &str) -> bool { self.word(0, w) || self.sym(0, w) }
    fn eat(&mut self, w: &str) -> bool { let y = self.is(w); if y { self.i += 1 } y }
    /// Several words in a row, or none of them.
    fn eats(&mut self, w: &str) -> bool { let n = w.split(' ').count(); let y = w.split(' ').enumerate().all(|(i, w)| self.word(i, w)); if y { self.i += n } y }
    fn need(&mut self, w: &str) -> Res<()> { for w in w.split(' ') { if !self.eat(w) { return Err(self.unexpected()) } } Ok(()) }
    fn can_name(&self, i: usize, joins: bool) -> bool {
        match self.v.get(self.i + i).map(|t| &t.t) { Some(T::Quoted(..) | T::Str(_)) => true, Some(T::Word(w)) => { let w = w.to_ascii_uppercase(); !RESERVED.contains(&&w[..]) && (joins || !JOINS.contains(&&w[..])) } _ => false }
    }
    fn name(&mut self) -> Res<String> {
        if !self.can_name(0, true) { return Err(self.unexpected()) }
        self.i += 1;
        match &self.v[self.i - 1].t { T::Word(w) => Ok(w.clone()), T::Quoted(w, _) | T::Str(w) => Ok(w.clone()), _ => unreachable!() }
    }
    /// A name that cannot be a word of joins: a type, a collation.
    fn plain_name(&mut self) -> Res<String> { if self.joiny(0) { return Err(self.unexpected()) } self.name() }
    fn joiny(&self, i: usize) -> bool { self.word(i, "INDEXED") || JOINS.iter().any(|w| self.word(i, w)) }
    fn dotted(&mut self) -> Res<(Option<String>, String)> { let a = self.name()?; if self.eat(".") { Ok((Some(a), self.name()?)) } else { Ok((None, a)) } }
    fn list<X>(&mut self, f: impl Fn(&mut Self) -> Res<X>) -> Res<Vec<X>> { let mut v = vec![f(self)?]; while self.eat(",") { v.push(f(self)?) } Ok(v) }
    fn names(&mut self) -> Res<Vec<String>> { self.need("(")?; let v = self.list(Self::name)?; self.need(")")?; Ok(v) }
    fn quiet(&mut self, no: bool) -> Res<bool> { if self.word(0, "IF") && self.word(1, if no { "NOT" } else { "EXISTS" }) { self.i += 1; if no { self.need("NOT")? } self.need("EXISTS")?; return Ok(true) } if no && self.word(0, "IF") { self.i += 1; return Err(self.unexpected()) } Ok(false) }

    // ---- statements ----

    fn stmt(&mut self) -> Res<Stmt> {
        if self.eat("EXPLAIN") { let q = self.eats("QUERY PLAN"); if self.is("EXPLAIN") { return Err(self.unexpected()) } return Ok(Stmt::Explain(q, Box::new(self.stmt()?))) }
        if self.is("SELECT") || self.is("VALUES") || self.is("WITH") || self.is("INSERT") || self.is("REPLACE") || self.is("UPDATE") || self.is("DELETE") { return self.data() }
        if self.eat("CREATE") { return self.create() }
        if self.eat("DROP") {
            let kind = ["table", "index", "view", "trigger"].into_iter().find(|k| self.eat(k)).ok_or_else(|| self.unexpected())?;
            let q = self.quiet(false)?;
            let (db, n) = self.dotted()?;
            return Ok(Stmt::Drop(kind, q, db, n));
        }
        if self.eat("ALTER") { return self.alter() }
        if self.eat("BEGIN") {
            let k = if self.eat("IMMEDIATE") { 1 } else if self.eat("EXCLUSIVE") { 2 } else { self.eat("DEFERRED"); 0 };
            if self.eat("TRANSACTION") && self.can_name(0, true) { self.i += 1 }
            return Ok(Stmt::Begin(k));
        }
        if self.eat("COMMIT") || self.eat("END") { if self.eat("TRANSACTION") && self.can_name(0, true) { self.i += 1 } return Ok(Stmt::Commit) }
        if self.eat("ROLLBACK") {
            if self.eat("TRANSACTION") && !self.is("TO") && self.can_name(0, true) { self.i += 1 }
            if self.eat("TO") { self.eat("SAVEPOINT"); return Ok(Stmt::Rollback(Some(self.name()?))) }
            return Ok(Stmt::Rollback(None));
        }
        if self.eat("SAVEPOINT") { return Ok(Stmt::Savepoint(self.name()?)) }
        if self.eat("RELEASE") { self.eat("SAVEPOINT"); return Ok(Stmt::Release(self.name()?)) }
        if self.eat("PRAGMA") {
            let (db, n) = self.dotted()?;
            let paren = self.eat("(");
            let v = if paren || self.eat("=") { Some(self.pragma_value()?) } else { None };
            if paren { self.need(")")? }
            return Ok(Stmt::Pragma(db, n.to_ascii_lowercase(), v));
        }
        if self.eat("ATTACH") { self.eat("DATABASE"); let f = self.expr()?; self.need("AS")?; return Ok(Stmt::Attach(f, self.expr()?)) }
        if self.eat("DETACH") { self.eat("DATABASE"); return Ok(Stmt::Detach(self.expr()?)) }
        if self.eat("VACUUM") { let n = if self.can_name(0, true) { Some(self.name()?) } else { None }; let f = if self.eat("INTO") { Some(self.expr()?) } else { None }; return Ok(Stmt::Vacuum(n, f)) }
        if self.eat("ANALYZE") { let n = if self.can_name(0, true) { Some(self.dotted()?.1) } else { None }; return Ok(Stmt::Analyze(n)) }
        if self.eat("REINDEX") { let n = if self.can_name(0, true) { Some(self.dotted()?.1) } else { None }; return Ok(Stmt::Reindex(n)) }
        Err(self.unexpected())
    }
    fn pragma_value(&mut self) -> Res<String> {
        let neg = if self.eat("-") { "-" } else { self.eat("+"); "" };
        let t = self.v[self.i].clone();
        self.i += 1;
        let named = { self.i -= 1; let y = self.can_name(0, true) || ["ON", "DELETE", "DEFAULT"].iter().any(|w| self.word(0, w)); self.i += 1; y };
        match t.t { T::Word(w) | T::Quoted(w, _) | T::Str(w) if named && neg.is_empty() => Ok(w), T::Int(_) | T::Real(_) => Ok(format!("{neg}{}", &self.s[t.a..t.b])), _ => { self.i -= 1; Err(self.unexpected()) } }
    }
    fn with(&mut self) -> Res<(Vec<Cte>, bool)> {
        if !self.eat("WITH") { return Ok((vec![], false)) }
        let rec = self.eat("RECURSIVE");
        let v = self.list(|p| {
            let name = p.name()?;
            let cols = if p.is("(") { p.names()? } else { vec![] };
            p.need("AS")?;
            if p.eat("NOT") { p.need("MATERIALIZED")? } else { p.eat("MATERIALIZED"); }
            p.need("(")?;
            let q = Rc::new(p.select()?);
            p.need(")")?;
            Ok(Cte { name, cols, q })
        })?;
        Ok((v, rec))
    }
    fn data(&mut self) -> Res<Stmt> {
        let (with, recursive) = self.with()?;
        if self.is("SELECT") || self.is("VALUES") { let mut s = self.select()?; if !with.is_empty() { (s.with, s.recursive) = (with, recursive) } return Ok(Stmt::Select(Rc::new(s))) }
        if self.is("INSERT") || self.is("REPLACE") {
            let or = if self.eat("REPLACE") { Some(Conflict::Replace) } else { self.need("INSERT")?; if self.eat("OR") { Some(self.conflict()?) } else { None } };
            self.need("INTO")?;
            let (db, table) = self.dotted()?;
            let alias = if self.eat("AS") { Some(self.name()?) } else { None };
            let cols = if self.is("(") { self.names()? } else { vec![] };
            let from = if self.eats("DEFAULT VALUES") { None } else { Some(Rc::new(self.select()?)) };
            let mut upserts = vec![];
            while from.is_some() && self.word(0, "ON") && self.word(1, "CONFLICT") {
                self.i += 2;
                let (mut on, mut filter) = (vec![], None);
                if self.eat("(") { on = self.list(Self::term)?; self.need(")")?; if self.eat("WHERE") { filter = Some(self.expr()?) } }
                self.need("DO")?;
                let set = if self.eat("NOTHING") { None } else { self.need("UPDATE SET")?; let s = self.assigns()?; Some((s, self.filter()?)) };
                upserts.push(Upsert { on, filter, set });
            }
            return Ok(Stmt::Insert(Insert { with, recursive, or, db, table, alias, cols, from, upserts, ret: self.returning()? }));
        }
        if self.eat("UPDATE") {
            let or = if self.eat("OR") { Some(self.conflict()?) } else { None };
            let (db, table, alias, hint) = self.target()?;
            self.need("SET")?;
            let set = self.assigns()?;
            let from = if self.eat("FROM") { Some(self.from()?) } else { None };
            let filter = self.filter()?;
            let ret = self.returning()?;
            let (order, limit, offset) = self.tail()?;
            return Ok(Stmt::Update(Update { with, recursive, or, db, table, alias, hint, set, from, filter, ret, order, limit, offset }));
        }
        self.need("DELETE FROM")?;
        let (db, table, alias, hint) = self.target()?;
        let filter = self.filter()?;
        let ret = self.returning()?;
        let (order, limit, offset) = self.tail()?;
        Ok(Stmt::Delete(Delete { with, recursive, db, table, alias, hint, filter, ret, order, limit, offset }))
    }
    fn target(&mut self) -> Res<(Option<String>, String, Option<String>, Hint)> { let (db, t) = self.dotted()?; let a = if self.eat("AS") { Some(self.name()?) } else { None }; Ok((db, t, a, self.hint()?)) }
    fn hint(&mut self) -> Res<Hint> { if self.eats("NOT INDEXED") { return Ok(Hint::Not) } if self.eats("INDEXED BY") { return Ok(Hint::By(self.name()?)) } Ok(Hint::None) }
    fn filter(&mut self) -> Res<Option<Expr>> { if self.eat("WHERE") { self.expr().map(Some) } else { Ok(None) } }
    fn returning(&mut self) -> Res<Vec<Out>> { if self.eat("RETURNING") { self.list(Self::out) } else { Ok(vec![]) } }
    fn assigns(&mut self) -> Res<Vec<Assign>> { self.list(|p| { let c = if p.is("(") { p.names()? } else { vec![p.name()?] }; p.need("=")?; Ok((c, p.expr()?)) }) }
    fn conflict(&mut self) -> Res<Conflict> {
        for (w, c) in [("ROLLBACK", Conflict::Rollback), ("ABORT", Conflict::Abort), ("FAIL", Conflict::Fail), ("IGNORE", Conflict::Ignore), ("REPLACE", Conflict::Replace)] { if self.eat(w) { return Ok(c) } }
        Err(self.unexpected())
    }
    fn on_conflict(&mut self) -> Res<Option<Conflict>> { if self.eats("ON CONFLICT") { self.conflict().map(Some) } else { Ok(None) } }
    fn create(&mut self) -> Res<Stmt> {
        let temp = self.eat("TEMP") || self.eat("TEMPORARY");
        if self.eat("TABLE") {
            let quiet = self.quiet(true)?;
            let (db, name) = self.dotted()?;
            let mut t = CreateTable { temp, quiet, db, name, cols: vec![], cons: vec![], without: false, strict: false, query: None };
            if self.eat("AS") { t.query = Some(Rc::new(self.select()?)); return Ok(Stmt::CreateTable(t)) }
            self.need("(")?;
            loop {
                if !t.cols.is_empty() && ["CONSTRAINT", "PRIMARY", "UNIQUE", "CHECK", "FOREIGN"].iter().any(|w| self.is(w)) {
                    // commas between table constraints may be left out
                    while !self.is(")") {
                        let n = if self.eat("CONSTRAINT") { Some(self.name()?) } else { None };
                        let c = if self.eat("PRIMARY") { self.need("KEY (")?; let c = self.list(Self::term)?; let auto = self.eat("AUTOINCREMENT"); self.need(")")?; TabCon::Primary(c, self.on_conflict()?, auto) }
                            else if self.eat("UNIQUE") { self.need("(")?; let c = self.list(Self::term)?; self.need(")")?; TabCon::Unique(c, self.on_conflict()?) }
                            else if self.eat("CHECK") { self.need("(")?; let e = self.expr()?; self.need(")")?; self.on_conflict()?; TabCon::Check(e) }
                            else if self.eat("FOREIGN") { self.need("KEY")?; let cols = self.names()?; self.need("REFERENCES")?; TabCon::Foreign(self.references(cols)?) }
                            else if n.is_some() { self.eat(","); continue } else { return Err(self.unexpected()) };
                        t.cons.push((n, c));
                        self.eat(",");
                    }
                    break;
                }
                t.cols.push(self.column()?);
                if !self.eat(",") { break }
            }
            self.need(")")?;
            loop {
                if self.eats("WITHOUT ROWID") { t.without = true } else if self.eat("STRICT") { t.strict = true } else if t.without || t.strict { return Err(self.unexpected()) } else { break }
                if !self.eat(",") { break }
            }
            return Ok(Stmt::CreateTable(t));
        }
        if self.eat("VIEW") {
            let quiet = self.quiet(true)?;
            let (db, name) = self.dotted()?;
            let cols = if self.is("(") { self.names()? } else { vec![] };
            self.need("AS")?;
            let q = Rc::new(self.select()?);
            if !self.names.is_empty() { return Err(Bad { message: "parameters are not allowed in views".into(), at: 0 }) }
            return Ok(Stmt::CreateView { temp, quiet, db, name, cols, q });
        }
        if self.eat("TRIGGER") {
            let quiet = self.quiet(true)?;
            let (db, name) = self.dotted()?;
            let time = if self.eat("AFTER") { Time::After } else if self.eats("INSTEAD OF") { Time::Instead } else { self.eat("BEFORE"); Time::Before };
            let binds = self.names.len();
            let event = if self.eat("DELETE") { Event::Delete } else if self.eat("INSERT") { Event::Insert } else { self.need("UPDATE")?; Event::Update(if self.eat("OF") { self.list(Self::name)? } else { vec![] }) };
            self.need("ON")?;
            let table = self.dotted()?.1;
            self.eats("FOR EACH ROW");
            let when = if self.eat("WHEN") { Some(self.expr()?) } else { None };
            self.need("BEGIN")?;
            let mut body = vec![];
            while !self.eat("END") { body.push(self.data()?); self.need(";")? }
            if body.is_empty() { self.i -= 1; return Err(self.unexpected()) }
            if self.names.len() > binds { return Err(Bad { message: "trigger cannot use variables".into(), at: 0 }) }
            return Ok(Stmt::CreateTrigger { temp, quiet, db, t: Box::new(Trigger { name, time, event, table, when, body }) });
        }
        if self.is("VIRTUAL") { return Err(Bad { message: "no such module: virtual tables are not supported yet".into(), at: self.v[self.i].a }) }
        let unique = self.eat("UNIQUE");
        self.need("INDEX")?;
        let quiet = self.quiet(true)?;
        let (db, name) = self.dotted()?;
        self.need("ON")?;
        let table = self.name()?;
        self.need("(")?;
        let cols = self.list(Self::term)?;
        self.need(")")?;
        Ok(Stmt::CreateIndex(CreateIndex { unique, quiet, db, name, table, cols, filter: self.filter()? }))
    }
    fn type_name(&mut self) -> Res<String> {
        let mut ty = vec![];
        while self.can_name(0, true) && !self.joiny(0) && !(self.word(0, "GENERATED") && self.word(1, "ALWAYS")) { ty.push(self.name()?) }
        let mut t = ty.join(" ");
        if !ty.is_empty() && self.is("(") {
            let a = self.v[self.i].a;
            self.i += 1;
            for n in 0..2 { if n == 1 && !self.eat(",") { break } if !self.eat("-") { self.eat("+"); } match self.v[self.i].t { T::Int(_) | T::Real(_) => self.i += 1, _ => return Err(self.unexpected()) } }
            self.need(")")?;
            t += &self.s[a..self.v[self.i - 1].b];
        }
        Ok(t)
    }
    fn column(&mut self) -> Res<Column> {
        let name = self.name()?;
        let ty = self.type_name()?;
        let mut cons = vec![];
        loop {
            let n = if self.eat("CONSTRAINT") { Some(self.name()?) } else { None };
            let c = if self.eat("PRIMARY") { self.need("KEY")?; let d = self.eat("DESC"); if !d { self.eat("ASC"); } let c = self.on_conflict()?; ColCon::Primary(d, c, self.eat("AUTOINCREMENT")) }
                else if self.eats("NOT NULL") { ColCon::NotNull(self.on_conflict()?) }
                else if self.eat("NULL") { self.on_conflict()?; continue }
                else if self.eat("UNIQUE") { ColCon::Unique(self.on_conflict()?) }
                else if self.eat("CHECK") { self.need("(")?; let e = self.expr()?; self.need(")")?; self.on_conflict()?; ColCon::Check(e) }
                else if self.eat("DEFAULT") {
                    ColCon::Default(if self.eat("(") { let e = self.expr()?; self.need(")")?; e } else {
                        let a = self.v[self.i].a;
                        let neg = self.eat("-");
                        if !neg { self.eat("+"); }
                        // a bare word is a string here
                        let mut e = if matches!(&self.v[self.i].t, T::Word(w) if !["NULL", "TRUE", "FALSE", "CURRENT_TIME", "CURRENT_DATE", "CURRENT_TIMESTAMP"].contains(&&w.to_ascii_uppercase()[..])) || matches!(self.v[self.i].t, T::Quoted(..)) { let n = self.name()?; Expr { k: Ex::Lit(Cell::Text(n.as_bytes().into())), at: (a, self.v[self.i - 1].b) } } else { self.primary()? };
                        if neg && matches!(e.k, Ex::Lit(Cell::Real(_))) && least(&self.s[e.at.0..e.at.1]) { e.k = Ex::Lit(Cell::Int(i64::MIN)) } else if neg { e = Expr { at: (a, e.at.1), k: Ex::Un(Un::Neg, Box::new(e)) } }
                        e
                    })
                }
                else if self.eat("COLLATE") { ColCon::Collate(self.name()?) }
                else if self.eat("REFERENCES") { ColCon::References(self.references(vec![name.clone()])?) }
                else if self.eats("GENERATED ALWAYS AS") || self.eat("AS") { self.need("(")?; let e = self.expr()?; self.need(")")?; let s = self.eat("STORED"); if !s { self.eat("VIRTUAL"); } ColCon::Generated(e, s) }
                else if self.eat("DEFERRABLE") || self.eats("NOT DEFERRABLE") { if self.eat("INITIALLY") && !self.eat("DEFERRED") { self.need("IMMEDIATE")? } continue }
                else if n.is_some() { continue } else { break };
            cons.push((n, c));
        }
        Ok(Column { name, ty, cons })
    }
    fn references(&mut self, cols: Vec<String>) -> Res<Foreign> {
        let table = self.name()?;
        let refs = if self.is("(") { self.names()? } else { vec![] };
        let mut f = Foreign { cols, table, refs, delete: Action::None, update: Action::None, deferred: false };
        loop {
            if self.eat("ON") {
                let del = self.eat("DELETE");
                if !del { self.need("UPDATE")? }
                let a = if self.eats("SET NULL") { Action::Null } else if self.eats("SET DEFAULT") { Action::Default } else if self.eat("CASCADE") { Action::Cascade } else if self.eat("RESTRICT") { Action::Restrict } else { self.need("NO ACTION")?; Action::None };
                if del { f.delete = a } else { f.update = a }
            } else if self.eat("MATCH") { self.name()?; }
            else if self.word(0, "DEFERRABLE") || (self.word(0, "NOT") && self.word(1, "DEFERRABLE")) {
                let no = self.eat("NOT");
                self.i += 1;
                if self.eat("INITIALLY") { if self.eat("DEFERRED") { f.deferred = !no } else { self.need("IMMEDIATE")? } }
            } else { return Ok(f) }
        }
    }
    fn alter(&mut self) -> Res<Stmt> {
        self.need("TABLE")?;
        let (db, t) = self.dotted()?;
        let a = if self.eat("RENAME") {
            if self.eat("TO") { Alter::Rename(self.name()?) } else { self.eat("COLUMN"); let a = self.name()?; self.need("TO")?; Alter::RenameColumn(a, self.name()?) }
        } else if self.eat("ADD") { self.eat("COLUMN"); let a = self.v[self.i].a; let c = self.column()?; Alter::Add(c, self.s[a..self.v[self.i - 1].b].into()) }
        else { self.need("DROP")?; self.eat("COLUMN"); Alter::Drop(self.name()?) };
        Ok(Stmt::Alter(db, t, a))
    }

    // ---- queries ----

    pub fn select(&mut self) -> Res<Select> {
        self.deeper()?;
        let (with, recursive) = self.with()?;
        let first = self.core()?;
        let mut rest = vec![];
        loop {
            let c = if self.eat("UNION") { if self.eat("ALL") { Compound::UnionAll } else { Compound::Union } } else if self.eat("EXCEPT") { Compound::Except } else if self.eat("INTERSECT") { Compound::Intersect } else { break };
            rest.push((c, self.core()?));
            if rest.len() >= 500 { return Err(Bad { message: "too many terms in compound SELECT".into(), at: self.v[self.i].a }) }
        }
        let (order, limit, offset) = self.tail()?;
        self.depth -= 1;
        Ok(Select { with, recursive, first, rest, order, limit, offset })
    }
    fn deeper(&mut self) -> Res<()> { self.depth += 1; if self.depth > 2500 { return Err(Bad { message: "Recursion limit".into(), at: self.v[self.i].a }) } Ok(()) }
    fn tail(&mut self) -> Res<(Vec<Term>, Option<Expr>, Option<Expr>)> {
        let order = if self.eats("ORDER BY") { self.list(Self::term)? } else { vec![] };
        if !self.eat("LIMIT") { return Ok((order, None, None)) }
        let a = self.expr()?;
        if self.eat("OFFSET") { let b = self.expr()?; return Ok((order, Some(a), Some(b))) }
        if self.eat(",") { let b = self.expr()?; return Ok((order, Some(b), Some(a))) }
        Ok((order, Some(a), None))
    }
    fn term(&mut self) -> Res<Term> {
        let e = self.expr()?;
        let desc = self.eat("DESC");
        if !desc { self.eat("ASC"); }
        let nulls = if self.eat("NULLS") { let f = self.eat("FIRST"); if !f { self.need("LAST")? } Some(f) } else { None };
        Ok(Term { e, desc, nulls })
    }
    fn core(&mut self) -> Res<Core> {
        if self.eat("VALUES") {
            let v = self.list(|p| { p.need("(")?; let v = p.list(Self::expr)?; p.need(")")?; Ok(v) })?;
            if v.iter().any(|r| r.len() != v[0].len()) { return Err(Bad { message: "all VALUES must have the same number of terms".into(), at: self.v[self.i].a }) }
            return Ok(Core::Values(v));
        }
        self.need("SELECT")?;
        let distinct = self.eat("DISTINCT");
        if !distinct { self.eat("ALL"); }
        let cols = self.list(Self::out)?;
        let from = if self.eat("FROM") { Some(self.from()?) } else { None };
        let filter = self.filter()?;
        let group = if self.eats("GROUP BY") { self.list(Self::expr)? } else { vec![] };
        let having = if self.eat("HAVING") { Some(self.expr()?) } else { None };
        let windows = if self.word(0, "WINDOW") && self.can_name(1, true) && self.word(2, "AS") { self.i += 1; self.list(|p| { let n = p.name()?; p.need("AS (")?; Ok((n, p.window()?)) })? } else { vec![] };
        Ok(Core::Query(Box::new(Query { distinct, cols, from, filter, group, having, windows })))
    }
    fn alias(&mut self) -> Res<Option<String>> {
        if self.eat("AS") { return self.name().map(Some) }
        // these would be names, but here they go on with the query
        let stop = ["WINDOW", "EXCEPT", "INTERSECT"].iter().any(|w| self.word(0, w)) && !(self.word(0, "WINDOW") && !self.word(2, "AS"));
        if self.can_name(0, false) && !stop && !self.word(0, "INDEXED") { self.name().map(Some) } else { Ok(None) }
    }
    fn out(&mut self) -> Res<Out> {
        if self.eat("*") { return Ok(Out::Star) }
        if self.can_name(0, true) && self.sym(1, ".") && self.sym(2, "*") { let n = self.name()?; self.i += 2; return Ok(Out::Of(n)) }
        let e = self.expr()?;
        Ok(Out::Expr(e, self.alias()?))
    }
    fn from(&mut self) -> Res<From> {
        let mut l = self.source()?;
        loop {
            let (mut kind, mut natural, mut any) = (Join::Inner, false, false);
            if self.eat(",") { any = true } else {
                let at = self.i;
                let (mut left, mut right, mut outer) = (false, false, false);
                while JOINS.iter().any(|w| self.is(w)) {
                    if self.eat("NATURAL") { natural = true } else if self.eat("LEFT") { left = true } else if self.eat("RIGHT") { right = true } else if self.eat("FULL") { (left, right) = (true, true) } else if self.eat("CROSS") { kind = Join::Cross } else if self.eat("OUTER") { outer = true } else { self.eat("INNER"); }
                }
                if self.eat("JOIN") { any = true } else if self.i > at { return Err(self.unexpected()) }
                if outer && !left && !right { self.i = at; return Err(self.unexpected()) }
                match (left, right) { (true, true) => kind = Join::Full, (true, _) => kind = Join::Left, (_, true) => kind = Join::Right, _ => {} }
            }
            if !any { return Ok(l) }
            let r = self.source()?;
            if natural && (self.is("ON") || self.is("USING")) { return Err(Bad { message: "a NATURAL join may not have an ON or USING clause".into(), at: self.v[self.i].a }) }
            let on = if self.eat("ON") { On::Expr(self.expr()?) } else if self.eat("USING") { On::Using(self.names()?) } else if natural { On::Natural } else { On::None };
            l = From::Join(Box::new(l), Box::new(r), kind, on);
        }
    }
    fn source(&mut self) -> Res<From> {
        if self.eat("(") {
            if self.is("SELECT") || self.is("VALUES") || self.is("WITH") { let q = Rc::new(self.select()?); self.need(")")?; return Ok(From::Query(q, self.alias()?)) }
            self.deeper()?;
            let f = self.from()?;
            self.depth -= 1;
            self.need(")")?;
            self.alias()?;
            return Ok(f);
        }
        let (db, name) = self.dotted()?;
        let args = if self.eat("(") { let v = if self.is(")") { vec![] } else { self.list(Self::expr)? }; self.need(")")?; Some(v) } else { None };
        let alias = self.alias()?;
        Ok(From::Table { db, name, args, alias, hint: self.hint()? })
    }
    /// After the opening parenthesis.
    fn window(&mut self) -> Res<Window> {
        let base = if self.can_name(0, true) && !["PARTITION", "ORDER", "ROWS", "RANGE", "GROUPS"].iter().any(|w| self.is(w)) { Some(self.name()?) } else { None };
        let partition = if self.eats("PARTITION BY") { self.list(Self::expr)? } else { vec![] };
        let order = if self.eats("ORDER BY") { self.list(Self::term)? } else { vec![] };
        let unit = if self.eat("ROWS") { Some(Unit::Rows) } else if self.eat("RANGE") { Some(Unit::Range) } else if self.eat("GROUPS") { Some(Unit::Groups) } else { None };
        let frame = match unit {
            None => None,
            Some(unit) => {
                let both = self.eat("BETWEEN");
                let from = self.bound()?;
                let to = if both { self.need("AND")?; self.bound()? } else { Bound::Current };
                if matches!(from, Bound::End) || matches!(to, Bound::Start) || (matches!(from, Bound::After(_)) && !matches!(to, Bound::After(_) | Bound::End)) || (matches!(from, Bound::Current) && matches!(to, Bound::Before(_))) { return Err(Bad { message: "unsupported frame specification".into(), at: self.v[self.i].a }) }
                let exclude = if self.eat("EXCLUDE") { if self.eats("NO OTHERS") { Exclude::None } else if self.eats("CURRENT ROW") { Exclude::Current } else if self.eat("GROUP") { Exclude::Group } else { self.need("TIES")?; Exclude::Ties } } else { Exclude::None };
                Some(Frame { unit, from, to, exclude })
            }
        };
        self.need(")")?;
        Ok(Window { base, partition, order, frame })
    }
    fn bound(&mut self) -> Res<Bound> {
        if self.eats("UNBOUNDED PRECEDING") { return Ok(Bound::Start) }
        if self.eats("UNBOUNDED FOLLOWING") { return Ok(Bound::End) }
        if self.eats("CURRENT ROW") { return Ok(Bound::Current) }
        let e = Box::new(self.expr()?);
        if self.eat("PRECEDING") { return Ok(Bound::Before(e)) }
        self.need("FOLLOWING")?;
        Ok(Bound::After(e))
    }

    // ---- expressions ----

    pub fn expr(&mut self) -> Res<Expr> {
        self.deeper()?;
        // the outermost one knows how high it is
        let outer = stack::is_big() && !std::mem::replace(&mut self.inside, true);
        let e = self.level(0)?;
        if outer { self.inside = false; if height(&e) > 1000 { return Err(Bad { message: "Expression tree is too large (maximum depth 1000)".into(), at: e.at.0 }) } }
        self.depth -= 1;
        Ok(e)
    }
    fn level(&mut self, min: u8) -> Res<Expr> {
        let a = self.v[self.i].a;
        let mut l = if min <= 3 && self.is("NOT") && !(self.word(1, "EXISTS") && false) {
            self.i += 1;
            self.deeper()?;
            let e = self.level(3)?;
            self.depth -= 1;
            Expr { at: (a, e.at.1), k: Ex::Un(Un::Not, Box::new(e)) }
        } else { self.unary()? };
        let bin = |k: Op, l: Expr, r: Expr| Expr { at: (l.at.0, r.at.1), k: Ex::Bin(k, Box::new(l), Box::new(r)) };
        loop {
            // from loosest to tightest: OR, AND, NOT, equality, comparison, bits, sums, products, ||, COLLATE
            let (op, lv) = match &self.v[self.i].t {
                T::Sym(s) => match *s {
                    "=" | "==" => (Op::Eq, 4), "<>" | "!=" => (Op::Ne, 4), "<" => (Op::Lt, 5), "<=" => (Op::Le, 5), ">" => (Op::Gt, 5), ">=" => (Op::Ge, 5),
                    "&" => (Op::BitAnd, 7), "|" => (Op::BitOr, 7), "<<" => (Op::Shl, 7), ">>" => (Op::Shr, 7), "+" => (Op::Add, 8), "-" => (Op::Sub, 8), "*" => (Op::Mul, 9), "/" => (Op::Div, 9), "%" => (Op::Rem, 9), "||" => (Op::Concat, 10), "->" => (Op::Arrow, 10), "->>" => (Op::Arrow2, 10),
                    _ => return Ok(l),
                },
                T::Word(w) => match &w.to_ascii_uppercase()[..] {
                    "OR" => (Op::Or, 1), "AND" => (Op::And, 2),
                    "IS" if min <= 4 => {
                        self.i += 1;
                        let not = self.eat("NOT");
                        let op = if self.eats("DISTINCT FROM") { if not { Op::Is } else { Op::IsNot } } else if not { Op::IsNot } else { Op::Is };
                        let r = self.level(5)?;
                        l = bin(op, l, r);
                        continue;
                    }
                    "ISNULL" | "NOTNULL" if min <= 4 => { let n = self.is("NOTNULL"); self.i += 1; l = Expr { at: (a, self.v[self.i - 1].b), k: Ex::Null(n, Box::new(l)) }; continue }
                    "NOT" | "BETWEEN" | "IN" | "LIKE" | "GLOB" | "REGEXP" | "MATCH" if min <= 4 => {
                        let not = self.word(0, "NOT");
                        let k = not as usize;
                        if not && self.word(1, "NULL") { self.i += 2; l = Expr { at: (a, self.v[self.i - 1].b), k: Ex::Null(true, Box::new(l)) }; continue }
                        if self.word(k, "BETWEEN") {
                            self.i += k + 1;
                            let x = self.level(5)?;
                            self.need("AND")?;
                            let y = self.level(5)?;
                            l = Expr { at: (a, y.at.1), k: Ex::Between(not, Box::new(l), Box::new(x), Box::new(y)) };
                            continue;
                        }
                        if self.word(k, "IN") {
                            self.i += k + 1;
                            let set = if self.eat("(") {
                                let s = if self.is(")") { Set::List(vec![]) } else if self.is("SELECT") || self.is("VALUES") || self.is("WITH") { Set::Query(Rc::new(self.select()?)) } else { Set::List(self.list(Self::expr)?) };
                                self.need(")")?;
                                s
                            } else { let (db, n) = self.dotted()?; let args = if self.eat("(") { let v = if self.is(")") { vec![] } else { self.list(Self::expr)? }; self.need(")")?; Some(v) } else { None }; Set::Table(db, n, args) };
                            l = Expr { at: (a, self.v[self.i - 1].b), k: Ex::In(not, Box::new(l), set) };
                            continue;
                        }
                        let Some(w) = ["LIKE", "GLOB", "REGEXP", "MATCH"].into_iter().find(|w| self.word(k, w)) else { return Ok(l) };
                        self.i += k + 1;
                        let r = self.level(5)?;
                        let esc = if self.eat("ESCAPE") { Some(Box::new(self.level(5)?)) } else { None };
                        l = Expr { at: (a, self.v[self.i - 1].b), k: Ex::Like(not, w.into(), Box::new(l), Box::new(r), esc) };
                        continue;
                    }
                    "COLLATE" => { self.i += 1; let c = self.plain_name()?; l = Expr { at: (a, self.v[self.i - 1].b), k: Ex::Collate(Box::new(l), c) }; continue }
                    _ => return Ok(l),
                },
                _ => return Ok(l),
            };
            if lv < min { return Ok(l) }
            self.i += 1;
            self.deeper()?;
            let r = self.level(lv + 1)?;
            self.depth -= 1;
            l = bin(op, l, r);
        }
    }
    fn unary(&mut self) -> Res<Expr> {
        let a = self.v[self.i].a;
        // `1 = NOT x = y` is `1 = (NOT (x = y))`
        if self.word(0, "NOT") { self.i += 1; self.deeper()?; let e = self.level(3)?; self.depth -= 1; return Ok(Expr { at: (a, e.at.1), k: Ex::Un(Un::Not, Box::new(e)) }) }
        for (w, u) in [("-", Un::Neg), ("+", Un::Plus), ("~", Un::BitNot)] {
            if self.eat(w) {
                if u == Un::Neg && matches!(self.v[self.i].t, T::Real(_)) && least(&self.s[self.v[self.i].a..self.v[self.i].b]) { self.i += 1; return Ok(Expr { k: Ex::Lit(Cell::Int(i64::MIN)), at: (a, self.v[self.i - 1].b) }) }
                self.deeper()?;
                let e = self.unary()?;
                self.depth -= 1;
                if u == Un::Neg && matches!(e.k, Ex::Lit(Cell::Real(_))) && least(self.s[e.at.0..e.at.1].trim_matches(|c: char| matches!(c, '(' | ')') || c.is_whitespace())) { return Ok(Expr { at: (a, e.at.1), k: Ex::Lit(Cell::Int(i64::MIN)) }) }
                return Ok(Expr { at: (a, e.at.1), k: Ex::Un(u, Box::new(e)) });
            }
        }
        self.primary()
    }
    fn variable(&mut self, v: &str) -> Res<usize> {
        if v == "?" { self.names.push(None); return Ok(self.names.len() - 1) }
        if let Some(n) = v.strip_prefix('?') {
            let n: usize = n.parse().ok().filter(|n| (1..=32766).contains(n)).ok_or_else(|| Bad { message: "variable number must be between ?1 and ?32766".into(), at: self.v[self.i - 1].a })?;
            if self.names.len() < n { self.names.resize(n, None) }
            self.names[n - 1].get_or_insert_with(|| v.into());
            return Ok(n - 1);
        }
        if let Some(i) = self.names.iter().position(|n| n.as_deref() == Some(v)) { return Ok(i) }
        self.names.push(Some(v.into()));
        Ok(self.names.len() - 1)
    }
    fn primary(&mut self) -> Res<Expr> {
        let Tok { t, a, b } = self.v[self.i].clone();
        let done = |p: &Self, k: Ex| Ok(Expr { k, at: (a, p.v[p.i - 1].b) });
        match t {
            T::Int(i) => { self.i += 1; done(self, Ex::Lit(Cell::Int(i))) }
            T::Real(f) => { self.i += 1; done(self, Ex::Lit(Cell::Real(f))) }
            T::Str(s) if !self.sym(1, ".") => { self.i += 1; done(self, Ex::Lit(Cell::Text(s.as_bytes().into()))) }
            T::Blob(v) => { self.i += 1; done(self, Ex::Lit(Cell::Blob(v.into()))) }
            T::Var(v) => { self.i += 1; let n = self.variable(&v)?; done(self, Ex::Bind(n)) }
            T::Sym("(") => {
                self.i += 1;
                if self.is("SELECT") || self.is("VALUES") || self.is("WITH") { let q = self.select()?; self.need(")")?; return done(self, Ex::Sub(Rc::new(q))) }
                let mut v = self.list(Self::expr)?;
                self.need(")")?;
                if v.len() > 1 { return done(self, Ex::Row(v)) }
                // parentheses matter only for where the expression starts and ends
                let e = v.pop().expect("one");
                done(self, e.k)
            }
            T::Word(w) => {
                let u = w.to_ascii_uppercase();
                let call = self.sym(1, "(");
                match &u[..] {
                    "NULL" => { self.i += 1; return done(self, Ex::Lit(Cell::Null)) }
                    "CURRENT_TIME" | "CURRENT_DATE" | "CURRENT_TIMESTAMP" if !call => { self.i += 1; return done(self, Ex::Call(Box::new(Call { name: u.to_ascii_lowercase(), distinct: false, star: false, args: vec![], order: vec![], filter: None, over: None }))) }
                    "CAST" if call => { self.i += 2; let e = self.expr()?; self.need("AS")?; let t = self.type_name()?; self.need(")")?; return done(self, Ex::Cast(Box::new(e), t)) }
                    "EXISTS" if call => { self.i += 2; let q = self.select()?; self.need(")")?; return done(self, Ex::Exists(Rc::new(q))) }
                    "CASE" => {
                        self.i += 1;
                        let x = if self.is("WHEN") { None } else { Some(Box::new(self.expr()?)) };
                        let mut v = vec![];
                        while self.eat("WHEN") { let c = self.expr()?; self.need("THEN")?; v.push((c, self.expr()?)) }
                        if v.is_empty() { return Err(self.unexpected()) }
                        let e = if self.eat("ELSE") { Some(Box::new(self.expr()?)) } else { None };
                        self.need("END")?;
                        return done(self, Ex::Case(x, v, e));
                    }
                    "RAISE" if call => {
                        self.i += 2;
                        if self.eat("IGNORE") { self.need(")")?; return done(self, Ex::Raise(Conflict::Ignore, None)) }
                        let k = self.conflict()?;
                        self.need(",")?;
                        let m = self.expr()?;
                        self.need(")")?;
                        return done(self, Ex::Raise(k, Some(Box::new(m))));
                    }
                    _ => {}
                }
                if matches!(&u[..], "CAST" | "RAISE" | "CURRENT_TIME" | "CURRENT_DATE" | "CURRENT_TIMESTAMP") { self.i += 1; return Err(self.unexpected()) }
                if call && (!RESERVED.contains(&&u[..]) || u == "REPLACE") { return self.call() }
                self.ids(a, b)
            }
            T::Quoted(..) if self.sym(1, "(") => self.call(),
            T::Quoted(..) | T::Str(_) => self.ids(a, b),
            _ => Err(self.unexpected()),
        }
    }
    fn ids(&mut self, a: usize, _: usize) -> Res<Expr> {
        let mut dq = matches!(self.v[self.i].t, T::Quoted(_, true));
        let mut v = vec![self.name()?];
        while v.len() < 3 && self.is(".") { self.i += 1; dq = false; v.push(self.name()?) }
        // TRUE and FALSE are numbers unless a column has the name
        Ok(Expr { k: Ex::Id(v, dq), at: (a, self.v[self.i - 1].b) })
    }
    fn call(&mut self) -> Res<Expr> {
        let a = self.v[self.i].a;
        let name = self.name()?.to_ascii_lowercase();
        self.need("(")?;
        let mut c = Call { name, distinct: false, star: false, args: vec![], order: vec![], filter: None, over: None };
        if self.eat("*") { c.star = true } else if !self.is(")") {
            c.distinct = self.eat("DISTINCT");
            if !c.distinct { self.eat("ALL"); }
            c.args = self.list(Self::expr)?;
            if self.eats("ORDER BY") { c.order = self.list(Self::term)? }
        }
        self.need(")")?;
        if self.word(0, "FILTER") && self.sym(1, "(") { self.i += 2; self.need("WHERE")?; c.filter = Some(self.expr()?); self.need(")")? }
        if self.word(0, "OVER") && (self.sym(1, "(") || self.can_name(1, true) && !self.word(1, "INDEXED")) { self.i += 1; c.over = Some(if self.eat("(") { Over::Window(self.window()?) } else { Over::Name(self.name()?) }) }
        Ok(Expr { k: Ex::Call(Box::new(c)), at: (a, self.v[self.i - 1].b) })
    }
}
