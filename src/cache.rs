//! Reuses parses between statements that differ only in numbers, strings and spacing.
//!
//! The parser sees text only through `lex::matches`: which terminals start at a position and where
//! they end. A statement's *shape* is its text with plain numbers, plain strings and runs of
//! white space replaced by placeholders, so equal shapes give equal matches everywhere, except
//! for terminals that depend on what a literal says, such as the date in `DATE '2024-02-30'`.
//! While parsing for the cache, the parser notes each literal where it could have used such a
//! terminal (`earley::Probe`). Those literals must match the same terminals to reuse the tree.
//! Anything unusual (comments, `$`, prefixed strings) is simply not cached.
use crate::earley::{Fail, Node, Probe, Tree};
use crate::grammar::{Grammar, Term};
use crate::lex::{self, Class};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::OnceLock;

/// A number or string and where it is.
#[derive(Clone, Copy)]
pub struct Lit { pub start: usize, pub end: usize, pub string: bool }

#[derive(Default)]
pub struct Shape {
    pub key: Vec<u8>,
    pub lits: Vec<Lit>,
    /// both ends of everything that was replaced; positions are stored relative to these
    marks: Vec<usize>,
    pub end: usize,
}

/// The shape of the statement at `p`, up to its `;` or the end of the text.
fn shape(s: &str, p: usize) -> Option<Shape> { let mut o = Shape::default(); o.read(s, p).then_some(o) }
impl Shape {
    /// Reads it into this one, reusing the space. False if the statement has something unusual.
    pub fn read(&mut self, s: &str, p: usize) -> bool { self.key.clear(); self.lits.clear(); self.marks.clear(); self.scan(s, p).is_some() }
    fn scan(&mut self, s: &str, p: usize) -> Option<()> {
    let o = self;
    let b = s.as_bytes();
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c >= 128;
    let space = |c: u8| matches!(c, 9..=13 | b' ');
    o.marks.push(p);
    let mut i = p;
    while let Some(&c) = b.get(i) {
        let start = i;
        match c {
            b';' => { o.key.push(c); o.end = i + 1; return Some(()) }
            _ if space(c) => {
                while b.get(i).is_some_and(|c| space(*c)) { i += 1 }
                // a line break lets a string continue
                o.key.push(if b[start..i].iter().any(|c| matches!(c, b'\n' | b'\r')) { b'\n' } else { b' ' });
                o.marks.extend([start, i]);
            }
            b'\'' => {
                if start > p && (word(b[start - 1]) || matches!(b[start - 1], b'&' | b'"')) { return None }
                i = lex::quoted(s, i, c)?;
                o.key.push(1);
                o.lits.push(Lit { start, end: i, string: true });
                o.marks.extend([start, i]);
            }
            b'"' => { i = lex::quoted(s, i, c)?; o.key.extend(&b[start..i]) }
            b'0'..=b'9' => {
                let digits = |mut i: usize| { while b.get(i).is_some_and(u8::is_ascii_digit) { i += 1 } i };
                i = digits(i);
                let mut form = 2;
                if b.get(i) == Some(&b'.') && b.get(i + 1) != Some(&b'.') { let e = digits(i + 1); form = if e == i + 1 { 3 } else { 4 }; i = e }
                if b.get(i).is_some_and(|c| word(*c)) {
                    while b.get(i).is_some_and(|c| word(*c)) { i += 1 }
                    o.key.extend(&b[start..i]);
                } else {
                    o.key.push(form);
                    o.lits.push(Lit { start, end: i, string: false });
                    o.marks.extend([start, i]);
                }
            }
            _ if word(c) => { while b.get(i).is_some_and(|c| word(*c)) { i += 1 } o.key.extend(&b[start..i]) }
            b'$' | 0..32 => return None,
            b'-' | b'/' if matches!(b.get(i..i + 2), Some(b"--" | b"/*")) => return None,
            _ => { o.key.push(c); i += 1 }
        }
    }
    o.key.push(0);
    o.end = i;
    Some(())
    }
}

/// Terminals whose match depends on what a number (first) or string (second) says.
pub fn content(g: &'static Grammar) -> &'static [Vec<u32>; 2] {
    static C: OnceLock<[Vec<u32>; 2]> = OnceLock::new();
    C.get_or_init(|| {
        let mut b = [vec![], vec![]];
        for (i, t) in g.terms.iter().enumerate() { if let Term::Lit { text, .. } = t { if text.starts_with(|c: char| c.is_ascii_digit()) { b[0].push(i as u32) } } }
        for (c, t) in &g.classes { if let Class::Chars(n) = c { b[n.ends_with("string") as usize].push(*t) } }
        b
    })
}
/// Which of some such terminals match, and how far; `usize::MAX` is the whole literal.
fn says(g: &'static Grammar, s: &str, l: Lit, want: &[u32]) -> Vec<(u32, usize)> {
    let rel = |e: usize| if e == l.end { usize::MAX } else { e - l.start };
    want.iter().filter_map(|t| match &g.terms[*t as usize] {
        // may say yes where a longer word would not do, which only makes this stricter
        Term::Lit { text, .. } => s[l.start..].starts_with(text).then(|| (*t, rel(l.start + text.len()))),
        _ => g.classes.iter().find(|c| c.1 == *t).and_then(|c| lex::scan(&c.0, s, l.start, &Default::default())).map(|e| (*t, rel(e))),
    }).collect()
}

/// A tree whose positions are (mark, distance past it).
struct Entry { nodes: Vec<Node>, links: Rc<[u32]>, end: usize, /** literal, terminals wanted there, and the ones that matched */ fixed: Vec<(usize, Vec<u32>, Vec<(u32, usize)>)> }

#[derive(Default)]
struct Cache { new: HashMap<Vec<u8>, Vec<Entry>>, old: HashMap<Vec<u8>, Vec<Entry>>, nodes: usize }
/// About 20 MB per generation; when one fills up, the one before it is dropped.
const LIMIT: usize = 400_000;
const VARIANTS: usize = 8;
thread_local! { static CACHE: RefCell<Cache> = RefCell::default(); }

fn pack(mark: usize, off: usize) -> usize { mark << 32 | off }

/// Returns the cached tree for the statement at `p`, or calls `parse` and remembers the result.
pub fn parse(g: &'static Grammar, s: &str, p: usize, parse: impl FnOnce(Option<&mut Probe>) -> Result<Tree, Fail>) -> Result<Tree, Fail> {
    let Some(sh) = shape(s, p).filter(|_| cfg!(target_pointer_width = "64")) else { return parse(None) };
    let hit = CACHE.with_borrow_mut(|c| {
        if !c.new.contains_key(&sh.key) { if let Some((k, v)) = c.old.remove_entry(&sh.key) { c.nodes += v.iter().map(|e| e.nodes.len()).sum::<usize>(); c.new.insert(k, v); } }
        let e = c.new.get(&sh.key)?.iter().find(|e| e.fixed.iter().all(|(i, want, got)| says(g, s, sh.lits[*i], want) == *got))?;
        let at = |x: usize| sh.marks[x >> 32] + (x & 0xFFFF_FFFF);
        Some(Tree { nodes: e.nodes.iter().map(|n| n.moved(at(n.start), at(n.end))).collect(), links: e.links.clone(), end: at(e.end) })
    });
    if let Some(t) = hit { return Ok(t) }
    let mut probe = Probe { lits: sh.lits.clone(), used: vec![vec![]; sh.lits.len()], split: false };
    let t = parse(Some(&mut probe))?;
    // a routine body may hold several `;`, and then the shape does not cover all of it
    if probe.split || t.end > sh.end || sh.marks.len() >> 31 != 0 { return Ok(t) }
    // a position inside something replaced has no counterpart in another statement
    let rel = |x: usize| {
        let i = sh.marks.partition_point(|m| *m <= x).checked_sub(1)?;
        let inside = i % 2 == 1 && x > sh.marks[i];
        (!inside && x - sh.marks[i] < 1 << 32).then(|| pack(i, x - sh.marks[i]))
    };
    let nodes: Option<Vec<Node>> = t.nodes.iter().map(|n| Some(n.moved(rel(n.start)?, rel(n.end)?))).collect();
    if let (Some(nodes), Some(end)) = (nodes, rel(t.end)) {
        let fixed = probe.used.into_iter().enumerate().filter(|u| !u.1.is_empty()).map(|(i, want)| { let got = says(g, s, sh.lits[i], &want); (i, want, got) }).collect();
        CACHE.with_borrow_mut(|c| {
            if c.nodes + nodes.len() > LIMIT { c.old = std::mem::take(&mut c.new); c.nodes = 0 }
            c.nodes += nodes.len();
            let v = c.new.entry(sh.key).or_default();
            if v.len() == VARIANTS { c.nodes -= v.remove(0).nodes.len() }
            v.push(Entry { nodes, links: t.links.clone(), end, fixed });
        });
    }
    Ok(t)
}

/// The literals of this shape whose content the parser looked at. `None` if its parse is not cached.
pub fn content_used(sh: &Shape) -> Option<Vec<usize>> {
    CACHE.with_borrow(|c| c.new.get(&sh.key).map(|v| { let mut u: Vec<usize> = v.iter().flat_map(|e| e.fixed.iter().map(|f| f.0)).collect(); u.sort(); u.dedup(); u }))
}
