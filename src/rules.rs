//! Syntax Rules that BNF cannot express and that need no catalog.
//! Anything depending on declared tables, types or routines is out of scope here.
use crate::earley::{self, Ctx, Kind, Stop, Tree};
use crate::{grammar, lex, syntax_error, Error};
use std::collections::HashSet;

struct V<'a> { s: &'a str, t: &'a Tree, up: Vec<u32>, e: Vec<Error> }

pub fn check(s: &str, t: &Tree) -> Vec<Error> {
    let mut up = vec![0; t.nodes.len()];
    for i in 0..t.nodes.len() { for k in t.kids(i as u32) { up[*k as usize] = i as u32 } }
    let mut v = V { s, t, up, e: vec![] };
    for n in 0..t.nodes.len() as u32 {
        if matches!(t.nodes[n as usize].kind, Kind::Nt(_)) { v.node(n) }
    }
    v.e.sort_by_key(|e| e.pos);
    v.e.dedup();
    v.e
}

/// Case-normal form: regular identifiers fold to upper case, delimited ones do not.
pub(crate) fn normal(id: &str) -> Result<String, String> {
    if let Some(d) = id.strip_prefix('"') { return Ok(d[..d.len() - 1].replace("\"\"", "\"")) }
    if id.len() > 2 && id[1..].starts_with("&\"") {
        let e = 2 + 1 + id[3..].char_indices().scan(false, |esc, (i, c)| {
            // find the closing quote, skipping doubled ones
            if c == '"' { if *esc { *esc = false; return Some(None) } 
                if id[3 + i + 1..].starts_with('"') { *esc = true; return Some(None) } return Some(Some(i)) }
            Some(None)
        }).flatten().next().unwrap();
        return unicode(&id[3..e].replace("\"\"", "\""), escape_char(&id[e + 1..])?);
    }
    Ok(id.to_uppercase())
}

pub(crate) fn escape_char(tail: &str) -> Result<char, String> {
    let Some(q) = tail.rfind('\'') else { return Ok('\\') };
    let body = &tail[tail.find('\'').unwrap() + 1..q];
    let mut it = body.chars();
    match (it.next(), it.next()) {
        (Some(c), None) if !(c.is_ascii_hexdigit() || c == '+' || c == '"' || c == '\'' || c.is_whitespace()) => Ok(c),
        _ => Err("UESCAPE needs one character that is not a hex digit, +, a quote or white space".into()),
    }
}

pub(crate) fn unicode(body: &str, esc: char) -> Result<String, String> {
    let c: Vec<char> = body.chars().collect();
    let (mut o, mut i) = (String::new(), 0);
    while i < c.len() {
        if c[i] != esc { o.push(c[i]); i += 1; continue }
        if c.get(i + 1) == Some(&esc) { o.push(esc); i += 2; continue }
        let (at, n) = if c.get(i + 1) == Some(&'+') { (i + 2, 6) } else { (i + 1, 4) };
        let hex: Option<String> = c.get(at..at + n).map(|h| h.iter().collect());
        let ch = hex.and_then(|h| if h.chars().all(|c| c.is_ascii_hexdigit()) { u32::from_str_radix(&h, 16).ok() } else { None }).and_then(char::from_u32);
        o.push(ch.ok_or("invalid Unicode escape")?);
        i = at + n;
    }
    Ok(o)
}

/// Joins `'a' <newline> 'b'`; maps decoded offsets back to source for error positions.
pub(crate) fn string_value(src: &str) -> (String, Vec<usize>) {
    let (mut o, mut map) = (String::new(), vec![]);
    let b = src.as_bytes();
    let mut i = src.find('\'').unwrap_or(src.len());
    while i < b.len() {
        i += 1;
        loop {
            if i >= b.len() { break }
            if b[i] == b'\'' {
                if b.get(i + 1) != Some(&b'\'') { break }
                map.push(i);
                o.push('\'');
                i += 2;
                continue;
            }
            let c = src[i..].chars().next().unwrap();
            for k in 0..c.len_utf8() { map.push(i + k) }
            o.push(c);
            i += c.len_utf8();
        }
        i = (i + 1).min(b.len());
        let (n, _) = lex::skip(src, i, &Ctx::default());
        if b.get(n) == Some(&b'\'') { i = n } else { break }
    }
    map.push(i.saturating_sub(1));
    (o, map)
}

pub(crate) fn int(s: &str) -> Option<u128> {
    let s = s.replace('_', "").to_uppercase();
    let (d, r) = match s.get(..2) { Some("0X") => (&s[2..], 16), Some("0O") => (&s[2..], 8), Some("0B") => (&s[2..], 2), _ => (&s[..], 10) };
    u128::from_str_radix(d, r).ok()
}

/// Constructs that start their own query scope.
const SCOPES: &[&str] = &["query expression", "subquery", "table subquery", "scalar subquery", "row subquery"];

impl<'a> V<'a> {
    fn err(&mut self, n: u32, m: impl Into<String>) {
        self.e.push(Error { pos: self.t.nodes[n as usize].start, message: m.into(), rule: true, ansi_only: false });
    }
    /// A rule that PostgreSQL does not share.
    fn ansi(&mut self, n: u32, m: impl Into<String>) {
        self.e.push(Error { pos: self.t.nodes[n as usize].start, message: m.into(), rule: true, ansi_only: true });
    }
    fn kids(&self, n: u32) -> &'a [u32] { self.t.kids(n) }
    fn text(&self, n: u32) -> &'a str { self.t.text(n, self.s) }
    fn kid(&self, n: u32, name: &str) -> Option<u32> { self.kids(n).iter().copied().find(|k| self.t.is(*k, name)) }
    fn has_word(&self, n: u32, w: &str) -> bool {
        self.kids(n).iter().any(|k| self.t.nodes[*k as usize].kind == Kind::Token && self.text(*k).eq_ignore_ascii_case(w))
    }
    /// Nearest descendants with one of `names`, in order, not descending into `stop`.
    fn find(&self, n: u32, names: &[&str], stop: &[&str]) -> Vec<u32> {
        let (mut out, mut st) = (vec![], self.kids(n).iter().rev().copied().collect::<Vec<_>>());
        while let Some(k) = st.pop() {
            let nm = self.t.name(k);
            if names.contains(&nm) { out.push(k) } else if !stop.contains(&nm) { st.extend(self.kids(k).iter().rev()) }
        }
        out
    }
    fn distinct(&mut self, items: Vec<u32>, what: &str) {
        let mut seen = HashSet::new();
        for i in items {
            let Ok(k) = normal(self.text(i)) else { continue };
            if !seen.insert(k) { self.err(i, format!("duplicate {what} {}", self.text(i))) }
        }
    }

    /// Follows single-child chains down to the named node.
    fn down(&self, mut n: u32, name: &str) -> Option<u32> {
        loop {
            if self.t.is(n, name) { return Some(n) }
            match self.kids(n) { [k] => n = *k, _ => return None }
        }
    }
    fn may_be_row(&self, mut n: u32) -> bool {
        loop {
            let p = self.up[n as usize];
            if self.kids(p).len() != 1 || p == n { return false }
            let nm = self.t.name(p);
            if nm == "value expression" || nm.contains("row value") || nm == "assigned row" { return true }
            n = p;
        }
    }
    fn in_subquery(&self, mut n: u32) -> bool {
        while n != 0 { n = self.up[n as usize]; if self.t.is(n, "subquery") { return true } }
        false
    }
    /// ANY (x) and SOME (x) are aggregates here but array comparisons in PostgreSQL.
    fn agg(&mut self, f: u32, m: String) {
        let t = self.text(f).to_uppercase();
        let quantifier = ["ANY", "SOME"].iter().any(|w| t.strip_prefix(w).is_some_and(|r| r.trim_start().starts_with('(')));
        if quantifier { self.ansi(f, m) } else { self.err(f, m) }
    }
    /// Number of columns, when it can be known without a catalog.
    fn degree(&self, n: u32) -> Option<usize> {
        match self.t.name(n) {
            "query specification" => {
                let l = self.kid(n, "select list")?;
                if self.has_word(l, "*") || self.kid(l, "asterisk").is_some() { return None }
                let subs = self.find(l, &["select sublist"], &[]);
                subs.iter().all(|s| self.down(*s, "derived column").is_some() || self.kids(*s).first().is_some_and(|k| self.t.is(*k, "derived column"))).then_some(subs.len())
            }
            "table value constructor" | "contextually typed table value constructor" => {
                let rows = self.rows(n);
                self.row_degree(*rows.first()?)
            }
            "explicit table" => None,
            "query expression" => self.degree(self.kid(n, "query expression body")?),
            "query expression body" | "query term" => {
                if self.find(n, &["corresponding spec"], &["query primary"]).iter().any(|c| self.kids(n).contains(c)) { return None }
                self.degree(self.kids(n)[0]).or_else(|| if self.kids(n).len() > 1 { self.degree(*self.kids(n).last()?) } else { None })
            }
            "query primary" | "simple table" | "subquery" | "table subquery" | "scalar subquery" | "row subquery" => {
                let q = self.kids(n).iter().copied().find(|k| self.t.name(*k).starts_with("query") || matches!(self.t.name(*k), "simple table" | "subquery" | "table value constructor" | "explicit table"))?;
                self.degree(q)
            }
            _ => None,
        }
    }
    fn rows(&self, n: u32) -> Vec<u32> {
        self.find(n, &["table row value expression", "contextually typed row value expression"], &["query expression"])
    }
    fn row_degree(&self, row: u32) -> Option<usize> {
        let mut n = row;
        loop {
            match self.t.name(n) {
                "explicit row value constructor" | "contextually typed row value constructor" | "row value constructor" => {
                    let k = self.kids(n);
                    if k.len() == 1 && self.t.nodes[k[0] as usize].kind != Kind::Token {
                        if self.t.name(k[0]).contains("row") { n = k[0]; continue }
                        return Some(1);
                    }
                    if self.kid(n, "row subquery").is_some() { return None }
                    let c = self.find(n, &["row value constructor element", "contextually typed row value constructor element", "common value expression", "contextually typed value specification", "boolean value expression"], &["query expression"]);
                    return Some(c.len());
                }
                "row value special case" => return Some(1),
                _ => match self.kids(n) { [k] => n = *k, _ => return Some(1) },
            }
        }
    }

    fn node(&mut self, n: u32) {
        const SQ: &[&str] = SCOPES;
        match self.t.name(n) {
            // a short plain one has nothing to check
            "regular identifier" if self.text(n).len() <= 128 && self.text(n).is_ascii() && !self.text(n).starts_with('"') => {}
            "regular identifier" | "delimited identifier" | "Unicode delimited identifier" => match normal(self.text(n)) {
                Err(m) => self.err(n, m),
                Ok(v) if v.chars().count() > 128 => self.ansi(n, "identifier is longer than 128 characters"),
                _ => {}
            },
            "Unicode character string literal" => {
                let src = self.text(n);
                let up = src.to_uppercase();
                let cut = up.rfind("UESCAPE").filter(|i| src[..*i].trim_end().ends_with('\'') && src[*i..].matches('\'').count() == 2 && up.len() == src.len());
                let r = cut.map_or(Ok('\\'), |i| escape_char(&src[i..])).and_then(|e| unicode(&string_value(&src[..cut.unwrap_or(src.len())]).0, e));
                if let Err(m) = r { self.err(n, m) }
            }
            "JSON path specification" => self.inner(n, "JSON path expression", true),
            "cast template" => self.inner(n, "datetime template", false),

            "table element list" => {
                let el = self.find(n, &["table element"], &[]);
                let cols: Vec<u32> = el.iter().flat_map(|e| self.find(*e, &["column definition"], &[])).collect();
                let like = el.iter().any(|e| !self.find(*e, &["like clause"], &[]).is_empty());
                if cols.is_empty() && !like { self.err(n, "a table needs at least one column") }
                self.distinct(cols.iter().filter_map(|c| self.kid(*c, "column name")).collect(), "column");
                let pk: Vec<u32> = self.find(n, &["unique specification"], SQ).into_iter().filter(|u| self.has_word(*u, "PRIMARY")).collect();
                if let Some(&x) = pk.get(1) { self.err(x, "a table can have only one PRIMARY KEY") }
                let id: Vec<u32> = self.find(n, &["identity column specification"], SQ);
                if let Some(&x) = id.get(1) { self.err(x, "a table can have only one identity column") }
            }
            "column name list" | "insert column list" | "object column list" => {
                let c = self.find(n, &["column name"], &[]);
                self.distinct(c, "column");
            }
            // SQL/PGQ, as corrected in 2026: an edge key matches its vertex key column for column
            "source vertex table" | "destination vertex table" => {
                let count = |v: &Self, names: &[&str]| v.find(n, names, &[]).first().map(|l| v.find(*l, &["column name"], &[]).len());
                let a = count(self, &["source vertex table key clause", "destination vertex table key clause"]);
                let b = count(self, &["referenced source column list", "referenced destination column list"]);
                if let (Some(a), Some(b)) = (a, b) { if a != b { self.err(n, format!("edge key has {a} columns but the vertex key it references has {b}")) } }
            }
            "referential constraint definition" => {
                let a = self.kid(n, "referencing column list").map(|l| self.find(l, &["column name"], &[]).len());
                let b = self.find(n, &["referenced column list"], &[]).first().map(|l| self.find(*l, &["column name"], &[]).len());
                if let (Some(a), Some(b)) = (a, b) { if a != b { self.err(n, format!("FOREIGN KEY has {a} columns but references {b}")) } }
            }
            "with list" => {
                let q = self.kids(n).iter().filter_map(|e| self.kid(*e, "query name")).collect();
                self.distinct(q, "WITH query name");
            }
            "with list element" => {
                let c = self.kid(n, "with column list").map(|l| self.find(l, &["column name"], &[]).len());
                let d = self.kid(n, "table subquery").and_then(|q| self.degree(q));
                self.columns_match(n, c, d);
            }
            "view definition" => {
                let c = self.find(n, &["column name list"], SQ).first().map(|l| self.find(*l, &["column name"], &[]).len());
                let d = self.kid(n, "query expression").and_then(|q| self.degree(q));
                self.columns_match(n, c, d);
            }
            "table value constructor" | "contextually typed table value constructor" => {
                let r = self.rows(n);
                let d = r.first().and_then(|r| self.row_degree(*r));
                for x in r.iter().skip(1) {
                    if let (Some(a), Some(b)) = (d, self.row_degree(*x)) {
                        if a != b { self.err(*x, format!("VALUES rows differ in length: {a} and {b}")) }
                    }
                }
            }
            "from constructor" | "from subquery" => {
                let c = self.kid(n, "insert column list").map(|l| self.find(l, &["column name"], &[]).len());
                let Some(c) = c else { return };
                let d = self.kid(n, "contextually typed table value constructor").or_else(|| self.kid(n, "query expression")).and_then(|q| self.degree(q));
                if let Some(d) = d { if c != d { self.err(n, format!("INSERT names {c} columns but supplies {d} values")) } }
            }
            "query expression body" | "query term" if self.kids(n).len() > 1 && self.kid(n, "corresponding spec").is_none() => {
                let (a, b) = (self.degree(self.kids(n)[0]), self.degree(*self.kids(n).last().unwrap()));
                if let (Some(a), Some(b)) = (a, b) { if a != b { self.err(n, format!("set operation on {a} and {b} columns")) } }
            }
            // the same text can be a <row subquery> wherever a whole row may stand
            "scalar subquery" if !self.may_be_row(n) => if let Some(d) = self.degree(n).filter(|d| *d != 1) { self.err(n, format!("scalar subquery returns {d} columns")) },
            "set clause list" => {
                let t = self.kids(n).iter().copied().flat_map(|c| self.find(c, &["set target"], &["update source", "assigned row"])).filter_map(|t| self.down(t, "object column")).collect();
                self.distinct(t, "SET target");
            }
            "SQL parameter declaration list" => {
                let p = self.find(n, &["SQL parameter name"], &["SQL parameter default", "parameter default"]);
                self.distinct(p, "parameter");
            }
            "exact numeric type" => {
                let p = self.kid(n, "precision").and_then(|p| int(self.text(p)));
                let s = self.kid(n, "scale").and_then(|p| int(self.text(p)));
                if let (Some(p), Some(s)) = (p, s) { if s > p { self.ansi(n, format!("scale {s} is greater than precision {p}")) } }
            }
            "precision" | "length" | "character length" | "interval leading field precision" if int(self.text(n)) == Some(0) => self.err(n, format!("{} must be greater than 0", self.t.name(n))),

            // inside a subquery the aggregate may belong to an outer query's HAVING
            "where clause" | "join condition" | "group by clause" if !self.in_subquery(n) => {
                let w = self.t.name(n);
                for f in self.find(n, &["aggregate function", "window function"], SQ) { self.agg(f, format!("{} not allowed in <{w}>", self.t.name(f))) }
            }
            "having clause" => for f in self.find(n, &["window function"], SQ) { self.err(f, "window function not allowed in <having clause>") },
            // SUM(SUM(x)) OVER (...) is a window function over an aggregate, which is fine
            "aggregate function" => for f in self.find(n, if self.t.is(self.up[n as usize], "window function type") { &["window function"] } else { &["aggregate function", "window function"] }, SQ) { self.agg(f, format!("{} nested in an aggregate function", self.t.name(f))) },

            "date string" | "time string" | "timestamp string" => self.datetime(n),
            "interval literal" => self.interval(n),
            "sqlstate value" => if let Some(l) = self.kid(n, "character string literal") {
                let v = string_value(self.text(l)).0;
                if v.len() != 5 || !v.bytes().all(|c| c.is_ascii_digit() || c.is_ascii_uppercase()) { self.err(l, "SQLSTATE is five digits or upper-case letters") }
                else if v.starts_with("00") { self.err(l, "SQLSTATE class 00 (successful completion) cannot be used here") }
            },
            _ => {}
        }
        // <beginning label> / <ending label> pairs in SQL/PSM
        if let Some(e) = self.kid(n, "ending label") {
            let b = self.kid(n, "beginning label");
            let same = b.is_some_and(|b| normal(self.text(b)).ok() == normal(self.text(e)).ok());
            if !same { self.err(e, format!("ending label {} does not match the beginning label", self.text(e))) }
        }
    }

    fn columns_match(&mut self, n: u32, c: Option<usize>, d: Option<usize>) {
        if let (Some(c), Some(d)) = (c, d) {
            // PostgreSQL lets the names cover only the leading columns
            let m = format!("{c} column names for {d} columns");
            if c < d { self.ansi(n, m) } else if c > d { self.err(n, m) }
        }
    }

    fn inner(&mut self, n: u32, start: &str, json: bool) {
        let base = self.t.nodes[n as usize].start;
        let (v, map) = string_value(self.text(n));
        let g = if json { grammar::token() } else { grammar::chars() };
        let ctx = Ctx { json, chars: !json, ..Ctx::default() };
        if let Err(f) = earley::parse(g, g.ids[start], &v, 0, &ctx, Stop::Full) {
            let e = syntax_error(g, &v, &f, &ctx);
            self.e.push(Error { pos: base + map[f.pos.min(map.len() - 1)], message: format!("in <{start}>: {}", e.message), rule: true, ansi_only: true });
        }
    }

    fn datetime(&mut self, n: u32) {
        let v = self.text(n).trim_matches('\'').to_string();
        let kind = self.t.name(n);
        let (d, t) = match kind { "date string" => (Some(&v[..]), None), "time string" => (None, Some(&v[..])), _ => v.split_once(' ').map_or((None, None), |x| (Some(x.0), Some(x.1))) };
        let num = |s: &str| int(s).unwrap_or(u128::MAX);
        if let Some(d) = d {
            let f: Vec<u128> = d.split('-').map(num).collect();
            let leap = f[0] % 4 == 0 && (f[0] % 100 != 0 || f[0] % 400 == 0);
            let days = match f[1] { 2 => 28 + leap as u128, 4 | 6 | 9 | 11 => 30, 1..=12 => 31, _ => 0 };
            if f[0] == 0 || f[0] > 9999 || f[2] == 0 || f[2] > days { self.err(n, format!("'{d}' is not a valid date")) }
        }
        if let Some(t) = t {
            let (t, z) = match t.find(['+', '-']) { Some(i) => (&t[..i], Some(&t[i + 1..])), None => (t, None) };
            let f: Vec<&str> = t.split(':').collect();
            let sec = num(f[2].split('.').next().unwrap());
            // seconds may exceed 59 to allow for leap seconds
            if num(f[0]) > 23 || num(f[1]) > 59 || sec > 61 { self.err(n, format!("'{t}' is not a valid time")) }
            if let Some((h, m)) = z.and_then(|z| z.split_once(':')) {
                if num(h) > 14 || num(m) > 59 || (num(h) == 14 && num(m) > 0) { self.ansi(n, "time zone displacement is outside -14:00 to +14:00") }
            }
        }
    }

    fn interval(&mut self, n: u32) {
        let (Some(s), Some(q)) = (self.kid(n, "interval string"), self.kid(n, "interval qualifier")) else { return };
        const F: [&str; 6] = ["YEAR", "MONTH", "DAY", "HOUR", "MINUTE", "SECOND"];
        let qt = self.text(q).to_uppercase();
        let f: Vec<usize> = qt.split(|c: char| !c.is_ascii_alphabetic()).filter_map(|w| F.iter().position(|x| *x == w)).collect();
        let (a, b) = (f[0], *f.last().unwrap());
        if a > b || (a == b && f.len() > 1) || (a < 2 && b >= 2) { return self.ansi(q, format!("invalid <interval qualifier> {}", self.text(q))) }
        let v = self.text(s).trim_matches('\'').trim_start_matches(['+', '-']);
        // separators expected between consecutive fields
        let sep = [b'-', 0, b' ', b':', b':'];
        let want: Vec<u8> = (a..b).map(|i| sep[i]).collect();
        let got: Vec<u8> = v.bytes().filter(|c| b"- :".contains(c)).collect();
        if want != got || (v.contains('.') && b != 5) { return self.ansi(s, format!("interval string does not match {}", self.text(q))) }
        for (i, x) in v.split(['-', ' ', ':']).enumerate().skip(1) {
            let max = [u128::MAX, 11, u128::MAX, 23, 59, 59][a + i];
            if int(x.split('.').next().unwrap()).is_some_and(|x| x > max) { self.ansi(s, format!("{} field out of range in interval", F[a + i])) }
        }
    }
}
