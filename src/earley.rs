//! Earley recognizer with on-demand scanning, first-set pruning and back pointers.
//! Accepts exactly the language of the grammar: any CFG, no precedence hacks.
use crate::cache::{self, Lit};
use crate::grammar::{Bits, Grammar, Sym};
use crate::lex::{self, Host};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;

#[derive(Clone, Default)]
pub struct Ctx {
    pub host: Option<Host>,
    pub json: bool,
    pub chars: bool,
    /// PostgreSQL's lexical rules for identifiers and strings, on top of ISO's
    pub slop: bool,
    /// nonterminals not allowed in this context (e.g. `?` in direct SQL)
    pub banned: HashSet<Sym>,
}

const END: u32 = u32::MAX;
impl State {
    fn list(&self, first: u32) -> impl Iterator<Item = u32> + '_ { std::iter::successors(Some(first), |i| Some(self.link[*i as usize]).filter(|i| *i != END)) }
}
/// Puts item `i` at the end of a list, and tells whether it is the first.
fn chain<K: std::hash::Hash + Eq>(m: &mut Map<K, (u32, u32)>, link: &mut Vec<u32>, k: K, i: u32) -> bool {
    link.resize(i as usize + 1, END);
    match m.entry(k) {
        std::collections::hash_map::Entry::Vacant(v) => { v.insert((i, i)); true }
        std::collections::hash_map::Entry::Occupied(mut o) => { link[std::mem::replace(&mut o.get_mut().1, i) as usize] = i; false }
    }
}

#[derive(Default)]
pub struct Fx(u64);
impl Hasher for Fx {
    fn finish(&self) -> u64 { self.0 }
    fn write(&mut self, b: &[u8]) { for x in b { self.write_u64(*x as u64) } }
    fn write_u32(&mut self, x: u32) { self.write_u64(x as u64) }
    fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x517cc1b727220a95) }
}
type Map<K, V> = HashMap<K, V, BuildHasherDefault<Fx>>;
type Set<K> = HashSet<K, BuildHasherDefault<Fx>>;

#[derive(Clone, Copy)]
enum Via { Start, Null, Term(usize, usize), Done(u32) }

#[derive(Clone, Copy)]
struct Item { rule: u32, dot: u16, origin: usize, prev: (usize, u32), via: Via }

#[derive(Default)]
struct State {
    items: Vec<Item>,
    seen: Set<(u32, u32, u64)>,
    /// items whose next symbol is this nonterminal: the first and the last
    waiting: Map<Sym, (u32, u32)>,
    /// completed items by (nonterminal, origin), every alternative reading: the first and the last
    done: Map<(Sym, u64), (u32, u32)>,
    /// for each item, the next one in its list; an item is in at most one
    link: Vec<u32>,
    /// symbols after the dot that could not start here, for error messages
    wanted: Vec<Sym>,
    /// terminals to look out for, and those that some item, pruned or not, could start with
    watch: Option<&'static [u32]>,
    watched: Vec<u32>,
}

pub struct Fail { pub pos: usize, pub expected: Vec<Sym> }

#[derive(Clone, Copy, PartialEq)]
pub enum Stop { Full, First, Longest }

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    /// a nonterminal of ISO's grammar or of dialect/slopsql.bnf
    Nt(&'static str),
    /// a nonterminal of PostgreSQL's gram.y
    Pg(u16),
    Token,
}

#[derive(Clone, Copy, Debug)]
pub struct Node { pub kind: Kind, pub start: usize, pub end: usize, /** a range of `Tree::links` */ kids: (u32, u32) }

impl Node { pub fn moved(&self, start: usize, end: usize) -> Node { Node { start, end, ..*self } } }

/// Concrete syntax tree in an arena; node 0 is the root.
pub struct Tree { pub nodes: Vec<Node>, pub links: Rc<[u32]>, pub end: usize }

/// A node while its tree is being built.
#[derive(Clone, Debug)]
pub struct Raw { pub kind: Kind, pub start: usize, pub end: usize, pub kids: Vec<u32> }

impl Tree {
    pub fn new(raw: Vec<Raw>, end: usize) -> Tree {
        let mut links: Vec<u32> = Vec::with_capacity(raw.len());
        let nodes = raw.iter().map(|n| { let a = links.len() as u32; links.extend(&n.kids); Node { kind: n.kind, start: n.start, end: n.end, kids: (a, links.len() as u32) } }).collect();
        Tree { nodes, links: links.into(), end }
    }
    pub fn kids(&self, n: u32) -> &[u32] { let (a, b) = self.nodes[n as usize].kids; &self.links[a as usize..b as usize] }
}

/// Finds out which literals could have changed the parse by what they say. See `cache`.
pub struct Probe {
    pub lits: Vec<Lit>,
    /// for each literal, the content-dependent terminals that were wanted there
    pub used: Vec<Vec<u32>>,
    /// some reading went into the middle of a literal
    pub split: bool,
}

struct Chart { g: &'static Grammar, sets: BTreeMap<usize, State> }

pub fn recognize_chars(g: &'static Grammar, start: Sym, s: &str) -> bool {
    parse(g, start, s, 0, &Ctx { chars: true, ..Ctx::default() }, Stop::Full).is_ok()
}

pub fn parse(g: &'static Grammar, start: Sym, s: &str, from: usize, ctx: &Ctx, stop: Stop) -> Result<Tree, Fail> { parse_probed(g, start, s, from, ctx, stop, None) }

pub fn parse_probed(g: &'static Grammar, start: Sym, s: &str, from: usize, ctx: &Ctx, stop: Stop, mut probe: Option<&mut Probe>) -> Result<Tree, Fail> {
    // The fast pass accepts a subset, so its success is final. `Longest` needs every reading.
    if stop != Stop::Longest && !ctx.chars && !ctx.json {
        let r = run(g, start, s, from, ctx, stop, true, probe.as_deref_mut());
        // the dialect grammar leaves those readings to ANSI statements
        if r.is_ok() || ctx.slop { return r }
    }
    run(g, start, s, from, ctx, stop, false, probe)
}

#[allow(clippy::too_many_arguments)]
fn run(g: &'static Grammar, start: Sym, s: &str, from: usize, ctx: &Ctx, stop: Stop, fast: bool, mut probe: Option<&mut Probe>) -> Result<Tree, Fail> {
    let nt0 = g.nt0();
    let mut c = Chart { g, sets: BTreeMap::new() };
    c.sets.insert(from, State::default());
    let mut best: Option<(usize, u32)> = None;
    let mut cur = from;
    let mut last = (from, vec![start]);
    // the step in which each nonterminal was last predicted; the banned ones always were
    let (mut predicted, mut step) = (vec![0u32; g.by_lhs.len()], 0);
    for n in &ctx.banned { predicted[(n - nt0) as usize] = u32::MAX }
    let mut todo: Vec<Sym> = vec![];
    let mut segment = (0, 0); // (next `;`, last `[` before it)
    loop {
        let mut st = c.sets.remove(&cur).unwrap();
        let p = if ctx.chars { cur } else { lex::skip(s, cur, ctx).0 };
        let (can, toks) = lex::matches(g, s, p, ctx);
        if p >= segment.0 { segment = lex::bracket_ahead(s, p, ctx) }
        let bracket = p < segment.1;
        let lit = probe.as_ref().and_then(|b| {
            let i = b.lits.partition_point(|l| l.end <= p);
            b.lits.get(i).filter(|l| l.start <= p).map(|l| (i, *l))
        });
        if let Some((_, l)) = lit { if l.start == p { st.watch = Some(&cache::content(g)[l.string as usize][..]) } else { probe.as_mut().unwrap().split = true } }
        step += 1;
        st.items.reserve(100);
        st.link.reserve(100);
        st.waiting.reserve(50);
        if cur == from { todo.push(start) }
        let mut i = 0;
        let mut finished: Option<u32> = None;
        loop {
            while let Some(n) = todo.pop() {
                let known = &mut predicted[(n - nt0) as usize];
                if *known >= step { continue }
                *known = step;
                for &r in &g.by_lhs[(n - nt0) as usize] {
                    if g.rule_first[r as usize].hits(&can) && (bracket || !g.needs_bracket[r as usize]) && !(fast && g.slow[r as usize]) {
                        push(g, &mut st, &can, Item { rule: r, dot: 0, origin: cur, prev: (0, 0), via: Via::Start });
                    }
                }
            }
            if i >= st.items.len() { break }
            let it = st.items[i];
            let rule = &g.rules[it.rule as usize];
            match rule.rhs.get(it.dot as usize) {
                Some(&n) if n >= nt0 => {
                    chain(&mut st.waiting, &mut st.link, n, i as u32);
                    todo.push(n);
                    if g.nullable[(n - nt0) as usize] {
                        push(g, &mut st, &can, Item { dot: it.dot + 1, prev: (cur, i as u32), via: Via::Null, ..it });
                    }
                }
                Some(_) => {}
                None => {
                    if it.origin == from && rule.lhs == start && finished.is_none() { finished = Some(i as u32) }
                    let first = chain(&mut st.done, &mut st.link, (rule.lhs, it.origin as u64), i as u32);
                    if it.origin != cur && first {
                        let o = &c.sets[&it.origin];
                        if let Some(w) = o.waiting.get(&rule.lhs) {
                            for j in o.list(w.0) {
                                let k = o.items[j as usize];
                                push(g, &mut st, &can, Item { dot: k.dot + 1, prev: (it.origin, j), via: Via::Done(i as u32), ..k });
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        if let (Some((i, _)), Some(w)) = (lit, st.watch) {
            for k in 0..st.items.len() { if let Some(&n) = g.rules[st.items[k].rule as usize].rhs.get(st.items[k].dot as usize) { note(g, n, w, &mut st.watched) } }
            let u = &mut probe.as_mut().unwrap().used[i];
            u.append(&mut st.watched);
            u.sort_unstable();
            u.dedup();
        }
        // scan
        for (j, it) in st.items.iter().enumerate() {
            let Some(&t) = g.rules[it.rule as usize].rhs.get(it.dot as usize) else { continue };
            if t >= nt0 { continue }
            for &(m, e) in &toks {
                if m == t {
                    // the completing set's lookahead is unknown until visited: defer pruning
                    let n = c.sets.entry(e).or_default();
                    let k = Item { dot: it.dot + 1, prev: (cur, j as u32), via: Via::Term(p, e), ..*it };
                    if n.seen.insert((k.rule, k.dot as u32, k.origin as u64)) { n.items.push(k) }
                }
            }
        }
        // symbols that kernel items wanted here
        if p >= last.0 {
            let mut w = std::mem::take(&mut st.wanted);
            for it in &st.items {
                if it.dot > 0 {
                    if let Some(&n) = g.rules[it.rule as usize].rhs.get(it.dot as usize) { w.push(n) }
                }
            }
            if cur == from { w.push(start) }
            w.sort_unstable();
            w.dedup();
            last = (p, w);
        }
        c.sets.insert(cur, st);
        if let Some(f) = finished {
            let ok = stop != Stop::Full || p == s.len();
            if ok { best = Some((cur, f)); }
            if ok && stop != Stop::Longest { break }
        }
        match c.sets.range(cur + 1..).next() { Some((&n, _)) => cur = n, None => break }
    }
    match best {
        Some((e, i)) => Ok(c.tree(e, i)),
        None => Err(Fail { pos: last.0, expected: last.1 }),
    }
}

/// Adds the watched terminals that `n` can start with.
fn note(g: &Grammar, n: Sym, watch: &[u32], out: &mut Vec<u32>) { for &t in watch { if (if n < g.nt0() { n == t } else { g.first[(n - g.nt0()) as usize].get(t as usize) }) && !out.contains(&t) { out.push(t) } } }

fn push(g: &Grammar, st: &mut State, can: &Bits, it: Item) {
    let r = &g.rules[it.rule as usize];
    // drop items whose next symbol cannot start with what is actually here
    if let Some(&n) = r.rhs.get(it.dot as usize) {
        let nt0 = g.nt0();
        let live = if n < nt0 { can.get(n as usize) } else { g.nullable[(n - nt0) as usize] || g.first[(n - nt0) as usize].hits(can) };
        if !live {
            if it.dot > 0 { st.wanted.push(n) }
            if let Some(w) = st.watch { note(g, n, w, &mut st.watched) }
            return;
        }
    }
    // a rule is predicted once, as its nonterminal is
    if it.dot == 0 || st.seen.insert((it.rule, it.dot as u32, it.origin as u64)) { st.items.push(it) }
}

impl Chart {
    fn tree(&self, end: usize, root: u32) -> Tree {
        let g = self.g;
        let lhs = |i: &Item| g.rules[i.rule as usize].lhs;
        let best = |e: usize, k: u32| -> u32 {
            let it = &self.sets[&e].items[k as usize];
            let n = lhs(it);
            if g.cyclic[(n - g.nt0()) as usize] { return k }
            let st = &self.sets[&e];
            st.done.get(&(n, it.origin as u64)).and_then(|v| st.list(v.0).min_by_key(|i| g.rank[st.items[*i as usize].rule as usize])).unwrap_or(k)
        };
        let root = best(end, root);
        let mut nodes = vec![];
        let first = &self.sets[&end].items[root as usize];
        nodes.push(Raw { kind: Kind::Nt(g.name(lhs(first))), start: first.origin, end, kids: vec![] });
        let mut work = vec![(end, root, 0u32)];
        while let Some((mut e, mut i, node)) = work.pop() {
            let mut kids = vec![];
            loop {
                let it = &self.sets[&e].items[i as usize];
                let id = nodes.len() as u32;
                match it.via {
                    Via::Start => break,
                    Via::Null => {}
                    Via::Term(a, b) => { nodes.push(Raw { kind: Kind::Token, start: a, end: b, kids: vec![] }); kids.push(id) }
                    Via::Done(k) => {
                        let k = best(e, k);
                        let ch = &self.sets[&e].items[k as usize];
                        nodes.push(Raw { kind: Kind::Nt(g.name(lhs(ch))), start: ch.origin, end: e, kids: vec![] });
                        kids.push(id);
                        work.push((e, k, id));
                    }
                }
                (e, i) = it.prev;
            }
            kids.reverse();
            nodes[node as usize].kids = kids;
        }
        // splice out auxiliary nodes created by [ ], { } and ...
        let aux = |n: &Raw| n.kind == Kind::Nt("");
        let mut out: Vec<Raw> = vec![];
        let mut work = vec![(0u32, None::<u32>)];
        while let Some((n, parent)) = work.pop() {
            let id = out.len() as u32;
            let src = &nodes[n as usize];
            out.push(Raw { kids: vec![], ..src.clone() });
            if let Some(p) = parent { out[p as usize].kids.push(id) }
            let mut stack: Vec<u32> = src.kids.iter().rev().copied().collect();
            let mut flat = vec![];
            while let Some(k) = stack.pop() {
                if aux(&nodes[k as usize]) { stack.extend(nodes[k as usize].kids.iter().rev()) } else { flat.push(k) }
            }
            // reverse so that children pop, and hence attach, left to right
            work.extend(flat.into_iter().rev().map(|k| (k, Some(id))));
        }
        // tighten starts past leading separators
        for i in (0..out.len()).rev() {
            if let (Some(&a), Some(&b)) = (out[i].kids.first(), out[i].kids.last()) {
                out[i].start = out[a as usize].start;
                out[i].end = out[b as usize].end;
            }
        }
        Tree::new(out, end)
    }
}
