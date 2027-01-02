//! Strict ISO/IEC 9075:2023 (SQL:2023) parser and validator.
//!
//! The parser runs ISO's own published BNF for all parts of the standard; there is no
//! hand-transcribed grammar. By default PostgreSQL syntax is accepted as well, parsed with
//! PostgreSQL's own grammar; `Dialect::Ansi` turns that off.
mod cache;
pub mod earley;
pub mod engine;
pub mod grammar;
pub mod host;
pub mod lex;
pub mod lite;
pub mod rules;
pub mod pg;
pub mod sqlite;
mod stack;
mod unicode;

use earley::{Ctx, Kind, Stop, Tree};
use grammar::{Grammar, Sym};
use lex::{Class, Host};

/// Where the SQL text appears. The standard allows different things in each place.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Context {
    /// `<direct SQL statement>`: no host variables, no `?`
    Direct,
    /// `<preparable statement>`: `?` allowed
    Prepared,
    /// `<SQL-client module definition>`: `:name` host parameters
    Module,
    /// `EXEC SQL ...` or `#sql ...`
    Embedded(Host),
    /// no context restrictions
    Any,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Error {
    pub pos: usize,
    pub message: String,
    /// false: not in the grammar. true: grammatical, but breaks a Syntax Rule.
    pub rule: bool,
    /// a Syntax Rule that PostgreSQL does not enforce
    pub ansi_only: bool,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Dialect {
    /// SQL:2023 plus PostgreSQL syntax, decided statement by statement
    Slop,
    /// SQL:2023 and nothing else
    Ansi,
}

pub struct Statement { pub start: usize, pub end: usize, pub tree: Tree }

impl Context {
    pub fn ctx(self) -> Ctx {
        let g = grammar::token();
        let ban = |names: &[&str]| names.iter().map(|n| g.ids[*n]).collect();
        const HOST: [&str; 2] = ["host parameter name", "host parameter specification"];
        const EMB: [&str; 2] = ["embedded variable name", "embedded variable specification"];
        const DYN: &str = "dynamic parameter specification";
        match self {
            Context::Direct => Ctx { banned: ban(&[HOST[0], HOST[1], EMB[0], EMB[1], DYN]), ..Ctx::default() },
            Context::Prepared => Ctx { banned: ban(&[HOST[0], HOST[1], EMB[0], EMB[1]]), ..Ctx::default() },
            Context::Module => Ctx { banned: ban(&[EMB[0], EMB[1], DYN]), ..Ctx::default() },
            Context::Embedded(h) => Ctx { host: Some(h), banned: ban(&[HOST[0], HOST[1], DYN]), ..Ctx::default() },
            Context::Any => Ctx { host: Some(Host::Any), ..Ctx::default() },
        }
    }
    pub fn start(self) -> &'static str {
        match self {
            Context::Direct | Context::Any => "direct SQL statement",
            Context::Prepared => "preparable statement",
            Context::Module => "SQL-client module definition",
            Context::Embedded(_) => "embedded SQL statement",
        }
    }
}

/// Parses all of `sql` as the named ISO nonterminal, then applies the Syntax Rules.
pub fn parse_as(sql: &str, nonterminal: &str, context: Context) -> Result<Tree, Vec<Error>> {
    let g = grammar::token();
    let start = *g.ids.get(nonterminal).ok_or_else(|| vec![Error { pos: 0, message: format!("no such nonterminal <{nonterminal}>"), rule: false, ansi_only: false }])?;
    let ctx = context.ctx();
    let t = earley::parse(g, start, sql, 0, &ctx, Stop::Full).map_err(|f| vec![syntax_error(g, sql, &f, &ctx)])?;
    let e = rules::check(sql, &t);
    if e.is_empty() { Ok(t) } else { Err(e) }
}

/// Parses a script of `;`-terminated statements, recovering after errors.
pub fn check_script(sql: &str, dialect: Dialect) -> (Vec<Statement>, Vec<Error>) {
    let g = grammar::token();
    let ctx = Context::Direct.ctx();
    let slop = dialect == Dialect::Slop;
    let (mut out, mut errs, mut p) = (vec![], vec![], 0);
    loop {
        p = lex::skip(sql, p, &ctx).0;
        if p >= sql.len() { return (out, errs) }
        if slop && sql[p..].starts_with('\\') && sql[..p].trim_end_matches([' ', '\t']).ends_with(['\n', ';']) | (p == 0) {
            // a psql meta-command such as \d or \set: the rest of the line is not SQL
            p += sql[p..].find('\n').unwrap_or(sql.len() - p);
            continue;
        }
        let mut ansi = earley::parse(g, g.ids["direct SQL statement"], sql, p, &ctx, Stop::First);
        if slop && ansi.as_ref().is_err_and(|f| f.pos >= sql.len()) {
            // psql runs a last statement that has no `;`
            ansi = earley::parse(g, g.ids["directly executable statement"], sql, p, &ctx, Stop::Full).or(ansi);
        }
        let (end, mut e) = match ansi {
            Ok(tree) => {
                let e = rules::check(sql, &tree);
                let end = tree.end;
                if e.is_empty() {
                    out.push(Statement { start: p, end, tree });
                    p = end;
                    continue;
                }
                (Some(end), e)
            }
            Err(f) => (None, vec![syntax_error(g, sql, &f, &ctx)]),
        };
        if slop && e.iter().all(|e| !e.rule || e.ansi_only) {
            match pg::statement(sql, p) {
                Ok(tree) => {
                    let end = tree.end;
                    out.push(Statement { start: p, end, tree });
                    p = end;
                    continue;
                }
                Err(f) => match mixed(sql, p) {
                    Ok(tree) => {
                        let r: Vec<Error> = rules::check(sql, &tree).into_iter().filter(|e| !e.ansi_only).collect();
                        let end = tree.end;
                        if r.is_empty() { out.push(Statement { start: p, end, tree }) }
                        errs.extend(r);
                        p = end;
                        continue;
                    }
                    // report whichever grammar understood more of the statement
                    Err(m) => {
                        let pg = Error { pos: f.pos, message: f.message, rule: false, ansi_only: false };
                        if !e[0].rule && pg.pos >= e[0].pos { e = vec![pg] }
                        if !e[0].rule && m.pos > e[0].pos { e = vec![m] }
                    }
                },
            }
        }
        p = end.unwrap_or_else(|| next_statement(sql, e[0].pos.max(p), &ctx));
        errs.extend(e);
    }
}

fn slop_ctx() -> Ctx {
    let g = grammar::slop();
    let banned = ["host parameter name", "host parameter specification", "embedded variable name", "embedded variable specification", "dynamic parameter specification"];
    Ctx { banned: banned.iter().map(|n| g.ids[*n]).collect(), slop: true, ..Ctx::default() }
}

/// Parses one statement with ISO's grammar plus dialect/slopsql.bnf. The final `;` is optional.
pub fn mixed(sql: &str, p: usize) -> Result<Tree, Error> {
    cache::parse(grammar::slop(), sql, p, |probe| parse_mixed(sql, p, probe, &slop_ctx())).map_err(|f| syntax_error(grammar::slop(), sql, &f, &slop_ctx()))
}
/// The same without the cache.
pub fn mixed_fresh(sql: &str, p: usize) -> Result<Tree, Error> { parse_mixed(sql, p, None, &slop_ctx()).map_err(|f| syntax_error(grammar::slop(), sql, &f, &slop_ctx())) }
/// With `?` allowed, as in a prepared statement.
pub(crate) fn mixed_params(sql: &str) -> Result<Tree, Error> {
    let g = grammar::slop();
    let mut ctx = slop_ctx();
    ctx.banned.remove(&g.ids["dynamic parameter specification"]);
    parse_mixed(sql, 0, None, &ctx).map_err(|f| syntax_error(g, sql, &f, &ctx))
}
fn parse_mixed(sql: &str, p: usize, mut probe: Option<&mut earley::Probe>, ctx: &Ctx) -> Result<Tree, earley::Fail> {
    let g = grammar::slop();
    let full = |probe: Option<&mut earley::Probe>| earley::parse_probed(g, g.ids["directly executable statement"], sql, p, ctx, Stop::Full, probe);
    // without a `;` only this can work; on failure the other attempt gives the better message
    let open = lex::bracket_ahead(sql, p, ctx).0 > sql.len();
    if open { if let Ok(t) = full(probe.as_deref_mut()) { return Ok(t) } }
    earley::parse_probed(g, g.ids["direct SQL statement"], sql, p, ctx, Stop::First, probe.as_deref_mut()).or_else(|f| {
        if open || f.pos < sql.len() { return Err(f) }
        full(probe).map_err(|_| f)
    })
}

/// End of the pure-ANSI statement at `p`, if there is one.
pub(crate) fn ansi_end(sql: &str, p: usize) -> Option<usize> {
    let g = grammar::token();
    earley::parse(g, g.ids["direct SQL statement"], sql, p, &Context::Direct.ctx(), Stop::First).ok().map(|t| t.end)
}

/// Offset just past the next `;` outside strings, quoted identifiers and comments.
pub(crate) fn next_statement(s: &str, mut p: usize, ctx: &Ctx) -> usize {
    loop {
        p = lex::skip(s, p, ctx).0;
        let Some(c) = s[p..].chars().next() else { return p };
        p += match c {
            ';' => return p + 1,
            '\'' | '"' => s[p + 1..].find(c).map_or(s.len() - p, |i| i + 2),
            '/' if s[p..].starts_with("/*") => return s.len(),
            c => c.len_utf8(),
        };
    }
}

pub fn syntax_error(g: &Grammar, s: &str, f: &earley::Fail, ctx: &Ctx) -> Error {
    let err = |m: String| Error { pos: f.pos, message: m, rule: false, ansi_only: false };
    let rest = &s[f.pos..];
    let word = lex::word_end(s, f.pos).map(|e| &s[f.pos..e]);
    if rest.starts_with("/*") && !ctx.json { return err("unterminated comment".into()) }
    let found = match (word, rest.chars().next()) {
        (Some(w), _) => format!("`{w}`"),
        (None, Some(c)) if c.is_ascii_digit() => format!("`{}`", &rest[..rest.find(|c: char| !c.is_alphanumeric() && c != '.' && c != '_').unwrap_or(rest.len())]),
        (None, Some(q @ ('\'' | '"'))) if rest[1..].find(q).is_none() => return err(format!("unterminated {q}")),
        (None, Some(c)) => format!("`{c}`"),
        (None, None) => "end of input".into(),
    };
    let mut names: Vec<String> = vec![];
    let mut wants_ident = false;
    let nt0 = g.nt0();
    let ident = g.classes.iter().find(|c| c.0 == Class::Ident).map(|c| c.1 as usize);
    let show = |s: Sym| -> Vec<String> {
        if s < nt0 { return vec![g.term_text(s as usize)] }
        let f = &g.first[(s - nt0) as usize];
        let n = f.iter().count();
        if g.name(s).is_empty() || n <= 3 {
            if n <= 12 { f.iter().map(|t| g.term_text(t)).collect() } else { vec![] }
        } else { vec![format!("<{}>", g.name(s))] }
    };
    for &n in f.expected.iter().filter(|n| !ctx.banned.contains(n)) {
        wants_ident |= n >= nt0 && ident.is_some_and(|i| g.first[(n - nt0) as usize].get(i));
        names.extend(show(n));
    }
    // plain keywords and punctuation first: they are the most useful
    names.sort_by_key(|n| (n.starts_with('<') && n.len() > 2, n.clone()));
    names.dedup();
    let more = names.len().saturating_sub(8);
    names.truncate(8);
    let mut m = format!("unexpected {found}");
    if !names.is_empty() {
        m += &format!("; expected {}", names.join(", "));
        if more > 0 { m += &format!(" (+{more} more)") }
    }
    if let Some(w) = word.filter(|w| wants_ident && g.reserved.contains(&w.to_uppercase())) {
        m += &format!(" (`{w}` is a reserved word; write \"{w}\" to use it as an identifier)");
    }
    err(m)
}

/// 1-based line and column.
pub fn line_col(s: &str, p: usize) -> (usize, usize) {
    let h = &s[..p.min(s.len())];
    (h.matches('\n').count() + 1, h.rsplit('\n').next().unwrap().chars().count() + 1)
}

impl Tree {
    pub fn is(&self, n: u32, name: &str) -> bool {
        matches!(self.nodes[n as usize].kind, Kind::Nt(s) if s == name)
    }
    pub fn name(&self, n: u32) -> &'static str {
        match self.nodes[n as usize].kind { Kind::Nt(s) => s, Kind::Pg(s) => pg::name(s), Kind::Token => "" }
    }
    pub fn text<'s>(&self, n: u32, sql: &'s str) -> &'s str {
        let x = &self.nodes[n as usize];
        &sql[x.start..x.end]
    }
    /// Indented dump. `full` keeps single-child chains; otherwise only their last link.
    pub fn dump(&self, sql: &str, full: bool) -> String {
        let mut out = String::new();
        let mut work = vec![(0u32, 0usize)];
        while let Some((mut n, d)) = work.pop() {
            while !full {
                let k = self.kids(n);
                if k.len() == 1 && self.nodes[k[0] as usize].kind != Kind::Token { n = k[0] } else { break }
            }
            let k = self.kids(n);
            let leaf = k.iter().all(|c| self.nodes[*c as usize].kind == Kind::Token) && k.len() <= 1;
            out += &"  ".repeat(d);
            match (self.nodes[n as usize].kind, leaf) {
                (Kind::Token, _) => out += &format!("{:?}", self.text(n, sql)),
                (_, true) => out += &format!("<{}> {:?}", self.name(n), self.text(n, sql)),
                _ => out += &format!("<{}>", self.name(n)),
            }
            out.push('\n');
            if !leaf || self.nodes[n as usize].kind == Kind::Token { work.extend(k.iter().rev().map(|c| (*c, d + 1))) }
        }
        out
    }
}
