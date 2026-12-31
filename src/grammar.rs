//! Loads ISO's BNF artifacts, merges all parts, and lowers EBNF to plain rules.
use crate::lex::Class;
use std::collections::HashMap;

include!(concat!(env!("OUT_DIR"), "/parts.rs"));

/// Terminals are `0..n_terms`; nonterminals are `n_terms..`.
pub type Sym = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Term {
    Lit { text: String, case_sensitive: bool, boundary: bool },
    Class(Class),
}

pub struct Rule {
    pub lhs: Sym,
    pub rhs: Vec<Sym>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Bits(pub Vec<u64>);
impl Bits {
    pub fn new(n: usize) -> Self { Bits(vec![0; n / 64 + 1]) }
    pub fn set(&mut self, i: usize) { self.0[i / 64] |= 1 << (i % 64) }
    pub fn get(&self, i: usize) -> bool { self.0[i / 64] >> (i % 64) & 1 == 1 }
    pub fn or(&mut self, o: &Bits) -> bool {
        let mut ch = false;
        for (a, b) in self.0.iter_mut().zip(&o.0) {
            ch |= *b & !*a != 0;
            *a |= b;
        }
        ch
    }
    pub fn hits(&self, o: &Bits) -> bool { self.0.iter().zip(&o.0).any(|(a, b)| a & b != 0) }
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.0.len() * 64).filter(|&i| self.get(i))
    }
}

pub struct Grammar {
    pub terms: Vec<Term>,
    pub names: Vec<String>, // nonterminal names; auxiliary ones are empty
    pub ids: HashMap<String, Sym>,
    pub rules: Vec<Rule>,
    pub by_lhs: Vec<Vec<u32>>,
    pub nullable: Vec<bool>,
    pub first: Vec<Bits>,
    pub rule_first: Vec<Bits>,
    pub words: HashMap<String, Vec<u32>>, // upper-cased pure words
    pub symbols: HashMap<u8, Vec<u32>>,   // everything else, by upper-cased first byte
    pub classes: Vec<(Class, u32)>,
    pub reserved: std::collections::HashSet<String>,
    /// words that some production follows with `(`
    pub called: std::collections::HashSet<String>,
    /// productions ISO defines only in prose and that have no scanner; they match nothing
    pub unscanned: Vec<Sym>,
    /// Part 15 rules of the form `<md-array value expression> [ ... ]`. A primary that starts
    /// with a whole expression makes parsing quadratic, so they are only tried when a `[`
    /// really lies ahead. This cannot change which text is accepted.
    pub needs_bracket: Vec<bool>,
    /// Alternatives the first, fast pass leaves out. Part 15 lets an unparenthesized array
    /// expression stand wherever a value may, so `a AND b AND c` has quadratically many
    /// readings. Nearly every statement parses without them; if not, the full grammar runs.
    pub slow: Vec<bool>,
    /// tree preference among alternatives when text is ambiguous: lower wins
    pub rank: Vec<u32>,
    /// nonterminals that may derive themselves over the same text
    pub cyclic: Vec<bool>,
}

/// Alternatives that only a catalog could justify over the plain reading of the same text.
const UNLIKELY: &[&str] = &["unsigned value specification", "SQL parameter reference", "SQL variable reference", "static method invocation", "JSON simplified accessor", "row value expression",
    "domain name", "path-resolved user-defined type name",
    "derived column", /* `t.*` is a <qualified asterisk> */];

// ---- minimal XML reader: exactly what the artifacts use ----

#[derive(Default, Debug)]
struct El {
    tag: String,
    name: String,
    text: String,
    kids: Vec<El>,
}

fn unescape(s: &str) -> String {
    let mut o = String::new();
    let mut r = s;
    while let Some(i) = r.find('&') {
        o += &r[..i];
        let j = r[i..].find(';').expect("entity") + i;
        match &r[i + 1..j] {
            "lt" => o.push('<'),
            "gt" => o.push('>'),
            "amp" => o.push('&'),
            "quot" => o.push('"'),
            "apos" => o.push('\''),
            e if e.starts_with("#x") => o.push(char::from_u32(u32::from_str_radix(&e[2..], 16).unwrap()).unwrap()),
            e if e.starts_with('#') => o.push(char::from_u32(e[1..].parse().unwrap()).unwrap()),
            e => panic!("unknown entity {e}"),
        }
        r = &r[j + 1..];
    }
    o + r
}

fn read_xml(src: &str) -> El {
    let mut s = &src[src.find("]>").expect("DTD end") + 2..];
    let mut stack = vec![El::default()];
    while let Some(i) = s.find('<') {
        stack.last_mut().unwrap().text += &unescape(&s[..i]);
        s = &s[i..];
        if s.starts_with("<!--") {
            s = &s[s.find("-->").unwrap() + 3..];
            continue;
        }
        // attribute values may contain '>' only when escaped in these files
        let j = s.find('>').unwrap();
        let body = &s[1..j];
        s = &s[j + 1..];
        if body.starts_with('/') {
            let e = stack.pop().unwrap();
            stack.last_mut().unwrap().kids.push(e);
            continue;
        }
        let (body, empty) = match body.strip_suffix('/') { Some(b) => (b, true), None => (body, false) };
        let tag = body.split_whitespace().next().unwrap().to_string();
        let name = body.find(" name=\"").map(|k| {
            let v = &body[k + 7..];
            unescape(&v[..v.find('"').unwrap()])
        }).unwrap_or_default();
        let e = El { tag, name, ..Default::default() };
        if empty { stack.last_mut().unwrap().kids.push(e) } else { stack.push(e) }
    }
    stack.pop().unwrap().kids.pop().unwrap()
}

// ---- lowering ----

/// Token: separators allowed between terminals. Char: raw characters, used inside
/// literals such as DATE '...' whose contents have their own grammar.
#[derive(Clone, Copy, PartialEq)]
pub enum Level { Token, Char }

struct Build {
    level: Level,
    terms: Vec<Term>,
    term_ids: HashMap<Term, u32>,
    names: Vec<String>,
    ids: HashMap<String, u32>,
    rules: Vec<(u32, Vec<i64>)>, // >=0 terminal, <0 nonterminal !id
}

impl Build {
    fn nt(&mut self, name: &str) -> u32 {
        if let Some(&i) = self.ids.get(name) { return i }
        let i = self.aux();
        self.names[i as usize] = name.into();
        self.ids.insert(name.into(), i);
        i
    }
    fn aux(&mut self) -> u32 {
        self.names.push(String::new());
        self.names.len() as u32 - 1
    }
    fn term(&mut self, t: Term) -> i64 {
        if let Some(&i) = self.term_ids.get(&t) { return i as i64 }
        self.terms.push(t.clone());
        self.term_ids.insert(t, self.terms.len() as u32 - 1);
        self.terms.len() as i64 - 1
    }
    fn literal(&mut self, e: &El, out: &mut Vec<i64>) {
        for w in e.text.split_whitespace() {
            let single = w.len() == 1;
            let case_sensitive = match e.tag.as_str() {
                "sjkw" | "bold" => true,
                "kw" => false,
                _ => w.chars().any(|c| c.is_ascii_lowercase()) || (single && self.level == Level::Char),
            };
            let wordy = w.ends_with(|c: char| c.is_alphanumeric());
            let boundary = self.level == Level::Token && wordy && !(single && e.tag == "terminalsymbol");
            let t = self.term(Term::Lit { text: w.into(), case_sensitive, boundary });
            out.push(t);
        }
    }
    fn seq(&mut self, kids: &[El]) -> Option<Vec<i64>> {
        let mut out: Vec<i64> = vec![];
        for e in kids {
            match e.tag.as_str() {
                "allAltsFrom" => return None,
                "seeTheRules" => {}
                "BNF" => {
                    if let Some(c) = Class::of(&e.name, self.level) {
                        let t = self.term(Term::Class(c));
                        // keep the ISO name visible in trees: wrap class terminals
                        let n = self.nt(&e.name);
                        if !self.rules.iter().any(|r| r.0 == n) { self.rules.push((n, vec![t])) }
                        out.push(!(n as i64));
                    } else {
                        let n = self.nt(&e.name);
                        out.push(!(n as i64));
                    }
                }
                "kw" | "sjkw" | "bold" | "terminalsymbol" => self.literal(e, &mut out),
                "opt" | "group" => {
                    let a = self.aux();
                    self.alts(a, &e.kids);
                    if e.tag == "opt" { self.rules.push((a, vec![])) }
                    out.push(!(a as i64));
                }
                "repeat" => {
                    let x = out.pop().expect("repeat target");
                    let a = self.aux();
                    self.rules.push((a, vec![x]));
                    self.rules.push((a, vec![!(a as i64), x]));
                    out.push(!(a as i64));
                }
                t => panic!("unexpected <{t}>"),
            }
        }
        Some(out)
    }
    fn alts(&mut self, lhs: u32, kids: &[El]) {
        if kids.iter().any(|k| k.tag == "alt") {
            for k in kids.iter().filter(|k| k.tag == "alt") {
                if let Some(s) = self.seq(&k.kids) { self.rules.push((lhs, s)) }
            }
        } else if let Some(s) = self.seq(kids) {
            self.rules.push((lhs, s));
        }
    }
}

fn collect_words(e: &El, out: &mut std::collections::HashSet<String>) {
    if e.tag == "kw" { out.insert(e.text.trim().to_uppercase()); }
    e.kids.iter().for_each(|k| collect_words(k, out));
}

/// Reads the notation of dialect/slopsql.bnf into the same shape as ISO's XML.
/// Returns (name, extends an ISO production, alternatives).
fn read_bnf(src: &str) -> Vec<(String, bool, El)> {
    let mut toks: Vec<String> = vec![];
    for l in src.lines().filter(|l| !l.starts_with('#')) {
        let mut r = l.trim_start();
        while let Some(c) = r.chars().next() {
            let n = match c {
                '<' => r.find('>').unwrap() + 1,
                '\'' => r[1..].find('\'').unwrap() + 2,
                _ => r.find(char::is_whitespace).unwrap_or(r.len()),
            };
            // `x...` after a name or bracket
            toks.push(r[..n].to_string());
            r = r[n..].trim_start();
        }
    }
    let toks: Vec<String> = toks.into_iter().flat_map(|t| match t.strip_suffix("...") { Some(h) if !h.is_empty() => vec![h.into(), "...".into()], _ => vec![t] }).collect();
    fn alts(t: &[String], i: &mut usize) -> Vec<El> {
        let (mut all, mut cur) = (vec![], El { tag: "alt".into(), ..El::default() });
        while *i < t.len() {
            let x = t[*i].as_str();
            if x == "]" || x == "}" || t.get(*i + 1).is_some_and(|n| n == "+=" || n == "::=") { break }
            *i += 1;
            let el = |tag: &str| El { tag: tag.into(), ..El::default() };
            match x {
                "|" => { all.push(std::mem::replace(&mut cur, el("alt"))) }
                "[" | "{" => {
                    let kids = alts(t, i);
                    *i += 1;
                    cur.kids.push(El { kids, ..el(if x == "[" { "opt" } else { "group" }) });
                }
                "..." => cur.kids.push(el("repeat")),
                _ if x.starts_with('<') => cur.kids.push(El { name: x[1..x.len() - 1].into(), ..el("BNF") }),
                _ if x.starts_with('\'') => cur.kids.push(El { text: x[1..x.len() - 1].into(), ..el("terminalsymbol") }),
                _ => cur.kids.push(El { text: x.into(), ..el("kw") }),
            }
        }
        all.push(cur);
        all
    }
    let (mut i, mut out) = (0, vec![]);
    while i < toks.len() {
        let name = toks[i][1..toks[i].len() - 1].to_string();
        let add = toks[i + 1] == "+=";
        i += 2;
        let kids = alts(&toks, &mut i);
        out.push((name, add, El { kids, ..El::default() }));
    }
    out
}

pub fn load(level: Level, dialect: Option<&str>) -> Grammar {
    let mut b = Build { level, terms: vec![], term_ids: HashMap::new(), names: vec![], ids: HashMap::new(), rules: vec![] };
    let mut reserved = Default::default();
    let mut prose = vec![];
    // Every cross-part redefinition in SQL:2023 is "all alternatives from part N" plus more,
    // so the merged language is the union of alternatives.
    for (_, src) in PARTS {
        for d in &read_xml(src).kids {
            if d.name == "reserved word" { collect_words(d, &mut reserved) }
            if Class::of(&d.name, level).is_some() { continue }
            let lhs = b.nt(&d.name);
            if d.kids[0].kids.iter().all(|k| k.tag == "seeTheRules") { prose.push(lhs); continue }
            b.alts(lhs, &d.kids[0].kids);
        }
    }
    if let Some(src) = dialect {
        for (name, add, d) in read_bnf(src) {
            assert_eq!(b.ids.contains_key(&name) && b.rules.iter().any(|r| r.0 == b.ids[&name]), add, "<{name}>: `+=` is for ISO's productions, `::=` for new ones");
            let lhs = b.nt(&name);
            b.alts(lhs, &d.kids);
        }
        for (n, i) in &b.ids { assert!(prose.contains(i) || Class::of(n, level).is_some() || b.rules.iter().any(|r| r.0 == *i), "<{n}> is not defined") }
    }
    // Class-defined names get their single class rule even if never referenced.
    for name in Class::names(level) {
        let n = b.nt(name);
        if !b.rules.iter().any(|r| r.0 == n) {
            let t = b.term(Term::Class(Class::of(name, level).unwrap()));
            b.rules.push((n, vec![t]));
        }
    }
    let nt0 = b.terms.len() as u32;
    let (nn, n_terms) = (b.names.len(), b.terms.len());
    let conv = |x: i64| if x >= 0 { x as u32 } else { !x as u32 + nt0 };
    let mut seen = std::collections::HashSet::new();
    let mut rules = vec![];
    for (l, r) in b.rules {
        let rhs: Vec<Sym> = r.into_iter().map(conv).collect();
        if rhs.len() == 1 && rhs[0] == l + nt0 { continue }
        if seen.insert((l, rhs.clone())) { rules.push(Rule { lhs: l + nt0, rhs }) }
    }
    let mut by_lhs = vec![vec![]; nn];
    for (i, r) in rules.iter().enumerate() { by_lhs[(r.lhs - nt0) as usize].push(i as u32) }
    let mut nullable = vec![false; nn];
    let mut first: Vec<Bits> = vec![Bits::new(n_terms); nn];
    loop {
        let mut ch = false;
        for r in &rules {
            let l = (r.lhs - nt0) as usize;
            let mut f = Bits::new(n_terms);
            let mut all = true;
            for &s in &r.rhs {
                if s < nt0 { f.set(s as usize); all = false; break }
                f.or(&first[(s - nt0) as usize]);
                if !nullable[(s - nt0) as usize] { all = false; break }
            }
            if all && !nullable[l] { nullable[l] = true; ch = true }
            ch |= first[l].or(&f);
        }
        if !ch { break }
    }
    let rule_first = rules.iter().map(|r| {
        let mut f = Bits::new(n_terms);
        for &s in &r.rhs {
            if s < nt0 { f.set(s as usize); break }
            f.or(&first[(s - nt0) as usize]);
            if !nullable[(s - nt0) as usize] { break }
        }
        f
    }).collect();
    let rank = rules.iter().enumerate().map(|(i, r)| {
        let odd = r.rhs.len() == 1 && r.rhs[0] >= nt0 && UNLIKELY.contains(&b.names[(r.rhs[0] - nt0) as usize].as_str());
        i as u32 + if odd { 1 << 30 } else { 0 }
    }).collect();
    let needs_bracket = rules.iter().map(|r| {
        let nm = |s: u32| if s >= nt0 { b.names[(s - nt0) as usize].as_str() } else { "" };
        r.rhs.len() > 1 && nm(r.rhs[0]) == "md-array value expression" && nm(r.rhs[1]) == "left bracket or trigraph"
    }).collect();
    let slow = rules.iter().map(|r| {
        let nm = |s: u32| if s >= nt0 { b.names[(s - nt0) as usize].as_str() } else { "" };
        nm(r.lhs) == "collection value expression" && r.rhs.len() == 1 && nm(r.rhs[0]) == "md-array value expression"
    }).collect();
    // Peel off nonterminals with no same-span successor; what remains can reach a cycle.
    let mut cyclic = vec![true; nn];
    loop {
        let mut ch = false;
        for l in 0..nn {
            let stuck = |s: &Sym| *s >= nt0 && cyclic[(*s - nt0) as usize];
            if cyclic[l] && !by_lhs[l].iter().any(|r| {
                let v = &rules[*r as usize].rhs;
                (0..v.len()).any(|i| stuck(&v[i]) && v.iter().enumerate().all(|(j, s)| i == j || (*s >= nt0 && nullable[(*s - nt0) as usize])))
            }) { cyclic[l] = false; ch = true }
        }
        if !ch { break }
    }
    let mut called = std::collections::HashSet::new();
    for r in &rules {
        for w in r.rhs.windows(2) {
            if let (true, Some(Term::Lit { text, .. })) = (w[1] >= nt0 && b.names[(w[1] - nt0) as usize] == "left paren", b.terms.get(w[0] as usize)) { called.insert(text.to_uppercase()); }
        }
    }
    let (mut words, mut symbols, mut classes) = (HashMap::<_, Vec<u32>>::new(), HashMap::<_, Vec<u32>>::new(), vec![]);
    for (i, t) in b.terms.iter().enumerate() {
        match t {
            Term::Class(c) => classes.push((c.clone(), i as u32)),
            Term::Lit { text, boundary: true, .. } if text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && text.starts_with(|c: char| c.is_ascii_alphabetic()) =>
                words.entry(text.to_uppercase()).or_default().push(i as u32),
            Term::Lit { text, .. } => symbols.entry(text.as_bytes()[0].to_ascii_uppercase()).or_default().push(i as u32),
        }
    }
    Grammar {
        ids: b.ids.into_iter().map(|(k, v)| (k, v + nt0)).collect(),
        terms: b.terms, names: b.names, rules, by_lhs, nullable, first, rule_first, words, symbols, classes, reserved, called, rank, cyclic, needs_bracket, slow,
        unscanned: prose.into_iter().map(|x| x + nt0).collect(),
    }
}

impl Grammar {
    pub fn nt0(&self) -> u32 { self.terms.len() as u32 }
    pub fn name(&self, s: Sym) -> &str { &self.names[(s - self.nt0()) as usize] }
    pub fn term_text(&self, t: usize) -> String {
        match &self.terms[t] { Term::Lit { text, .. } => text.clone(), Term::Class(c) => format!("<{}>", c.label()) }
    }
}

pub fn token() -> &'static Grammar {
    static G: std::sync::OnceLock<Grammar> = std::sync::OnceLock::new();
    G.get_or_init(|| load(Level::Token, None))
}
pub fn chars() -> &'static Grammar {
    static G: std::sync::OnceLock<Grammar> = std::sync::OnceLock::new();
    G.get_or_init(|| load(Level::Char, None))
}

/// ISO's grammar plus the additions in dialect/slopsql.bnf.
pub fn slop() -> &'static Grammar {
    static G: std::sync::OnceLock<Grammar> = std::sync::OnceLock::new();
    G.get_or_init(|| load(Level::Token, Some(include_str!("../dialect/slopsql.bnf"))))
}
