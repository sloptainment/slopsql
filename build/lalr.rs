//! LALR(1) table generator for PostgreSQL's gram.y (DeRemer & Pennello's method).
//! gram.y declares `%expect 0`; any unresolved conflict here is therefore a bug and panics.
use std::collections::{BTreeMap, HashMap};

type Bits = [u64; 12];
fn or(a: &mut Bits, b: &Bits) { for i in 0..12 { a[i] |= b[i] } }

pub struct Gram {
    pub syms: Vec<String>, // terminals first; 0 is end of input
    pub nterm: usize,
    pub rules: Vec<(u16, Vec<u16>)>, // rule 0 is start' -> stmt
    prec: Vec<Option<(u16, u8)>>,    // per terminal
    rule_prec: Vec<Option<u16>>,
}

fn strip_comments(s: &str) -> String {
    let b = s.as_bytes();
    let mut o = String::with_capacity(s.len());
    let mut i = 0;
    while i < b.len() {
        if b[i..].starts_with(b"/*") { i += 2 + s[i + 2..].find("*/").unwrap() + 2; o.push(' '); }
        else if b[i] == b'\'' || b[i] == b'"' {
            let q = b[i];
            let a = i;
            i += 1;
            while b[i] != q { if b[i] == b'\\' { i += 1 } i += 1 }
            i += 1;
            o += &s[a..i];
        } else { let n = s[i..].chars().next().unwrap().len_utf8(); o += &s[i..i + n]; i += n }
    }
    o
}

pub fn read(src: &str, start: &str) -> Gram {
    let body = src.find("%}").unwrap() + 2;
    let mut parts = src[body..].splitn(3, "\n%%");
    let (decl, rules) = (strip_comments(parts.next().unwrap()), strip_comments(parts.next().unwrap()));
    let mut syms = vec!["$end".to_string()];
    let mut ids: HashMap<String, u16> = HashMap::from([("$end".into(), 0)]);
    let mut prec: Vec<Option<(u16, u8)>> = vec![None];
    let mut level = 0;
    // declarations: each starts with % at the beginning of a line
    for d in decl.split("\n%").skip(1) {
        let mut w = d.split_whitespace();
        let kind = w.next().unwrap();
        let assoc = match kind { "token" => None, "left" => Some(0u8), "right" => Some(1), "nonassoc" => Some(2), _ => continue };
        if assoc.is_some() { level += 1 }
        for t in w.filter(|t| !t.starts_with('<')) {
            let id = *ids.entry(t.into()).or_insert_with(|| { syms.push(t.into()); prec.push(None); syms.len() as u16 - 1 });
            if let Some(a) = assoc { prec[id as usize] = Some((level, a)) }
        }
    }
    // rule tokens: names, 'c', : | ; %prec, with { actions } dropped
    let b = rules.as_bytes();
    let (mut i, mut toks) = (0, vec![]);
    while i < b.len() {
        match b[i] {
            c if c.is_ascii_whitespace() => i += 1,
            b'{' => {
                let mut d = 0;
                loop {
                    match b[i] {
                        b'{' => d += 1,
                        b'}' => { d -= 1; if d == 0 { i += 1; break } }
                        q @ (b'\'' | b'"') => { i += 1; while b[i] != q { if b[i] == b'\\' { i += 1 } i += 1 } }
                        _ => {}
                    }
                    i += 1;
                }
            }
            b'\'' => { toks.push(rules[i..i + 3].to_string()); i += 3 }
            b':' | b'|' | b';' => { toks.push((b[i] as char).to_string()); i += 1 }
            _ => {
                let e = i + 1 + b[i + 1..].iter().position(|c| !(c.is_ascii_alphanumeric() || *c == b'_')).unwrap();
                toks.push(rules[i..e].to_string());
                i = e;
            }
        }
    }
    let mut raw: Vec<(String, Vec<String>, Option<String>)> = vec![];
    let mut k = 0;
    while k < toks.len() {
        let lhs = toks[k].clone();
        assert_eq!(toks[k + 1], ":", "after {lhs}");
        k += 2;
        let (mut rhs, mut p) = (vec![], None);
        loop {
            let t = toks[k].clone();
            k += 1;
            match t.as_str() {
                "|" | ";" => { raw.push((lhs.clone(), std::mem::take(&mut rhs), p.take())); if t == ";" { break } }
                "%prec" => { p = Some(toks[k].clone()); k += 1 }
                _ => rhs.push(t),
            }
        }
    }
    let lhss: std::collections::HashSet<&str> = raw.iter().map(|r| r.0.as_str()).collect();
    for r in &raw { for t in &r.1 {
        if !lhss.contains(t.as_str()) && !ids.contains_key(t) { ids.insert(t.clone(), syms.len() as u16); syms.push(t.clone()); prec.push(None) }
    } }
    let nterm = syms.len();
    syms.push("$start".into());
    for r in &raw { if !ids.contains_key(&r.0) { ids.insert(r.0.clone(), syms.len() as u16); syms.push(r.0.clone()) } }
    let mut rules = vec![(nterm as u16, vec![ids[start]])];
    let mut rule_prec = vec![None];
    for (l, r, p) in raw {
        let rhs: Vec<u16> = r.iter().map(|t| ids[t]).collect();
        rule_prec.push(match p { Some(p) => prec[ids[&p] as usize].map(|x| x.0), None => rhs.iter().rev().find(|s| (**s as usize) < nterm).and_then(|s| prec[*s as usize]).map(|x| x.0) });
        rules.push((ids[&l], rhs));
    }
    Gram { syms, nterm, rules, prec, rule_prec }
}

pub const ERR: u16 = u16::MAX;
/// action encoding: ERR, or rule<<1 (reduce), or state<<1|1 (shift)
pub struct Tables { pub actions: Vec<Vec<(u16, u16)>>, pub default: Vec<u16>, pub gotos: Vec<Vec<(u16, u16)>> }

pub fn build(g: &Gram) -> Tables {
    let (nt, ns) = (g.nterm, g.syms.len());
    assert!(nt <= 12 * 64);
    let mut by: Vec<Vec<u16>> = vec![vec![]; ns];
    for (i, r) in g.rules.iter().enumerate() { by[r.0 as usize].push(i as u16) }
    let mut nullable = vec![false; ns];
    loop {
        let mut ch = false;
        for r in &g.rules { if !nullable[r.0 as usize] && r.1.iter().all(|s| nullable[*s as usize]) { nullable[r.0 as usize] = true; ch = true } }
        if !ch { break }
    }
    // LR(0)
    let mut ids: HashMap<Vec<(u16, u16)>, u32> = HashMap::new();
    let mut kernels = vec![vec![(0u16, 0u16)]];
    ids.insert(kernels[0].clone(), 0);
    let mut trans: Vec<BTreeMap<u16, u32>> = vec![];
    let mut reds: Vec<Vec<u16>> = vec![];
    let mut mark = vec![u32::MAX; ns];
    let mut s = 0;
    while s < kernels.len() {
        let mut items = kernels[s].clone();
        let mut i = 0;
        let mut next: BTreeMap<u16, Vec<(u16, u16)>> = BTreeMap::new();
        let mut red = vec![];
        while i < items.len() {
            let (r, d) = items[i];
            i += 1;
            match g.rules[r as usize].1.get(d as usize) {
                None => red.push(r),
                Some(&x) => {
                    next.entry(x).or_default().push((r, d + 1));
                    if x as usize >= nt && mark[x as usize] != s as u32 {
                        mark[x as usize] = s as u32;
                        items.extend(by[x as usize].iter().map(|r| (*r, 0)));
                    }
                }
            }
        }
        let mut t = BTreeMap::new();
        for (x, mut k) in next {
            k.sort_unstable();
            let n = kernels.len() as u32;
            let id = *ids.entry(k.clone()).or_insert_with(|| { kernels.push(k); n });
            t.insert(x, id);
        }
        trans.push(t);
        reds.push(red);
        s += 1;
    }
    // nonterminal transitions
    let mut tr = vec![];
    let mut tid: HashMap<(u32, u16), u32> = HashMap::new();
    for (p, t) in trans.iter().enumerate() { for (&x, _) in t.range(nt as u16..) { tid.insert((p as u32, x), tr.len() as u32); tr.push((p as u32, x)) } }
    let mut f: Vec<Bits> = vec![[0; 12]; tr.len()];
    let mut rel: Vec<Vec<u32>> = vec![vec![]; tr.len()];
    for (i, &(p, a)) in tr.iter().enumerate() {
        let r = trans[p as usize][&a];
        for &x in trans[r as usize].keys() {
            if (x as usize) < nt { f[i][x as usize / 64] |= 1 << (x % 64) } else if nullable[x as usize] { rel[i].push(tid[&(r, x)]) }
        }
        if p == 0 && a == g.rules[0].1[0] { f[i][0] |= 1 }
    }
    digraph(&rel, &mut f); // Read sets
    let mut inc: Vec<Vec<u32>> = vec![vec![]; tr.len()];
    let mut look: HashMap<(u32, u16), Vec<u32>> = HashMap::new();
    for (i, &(p, b)) in tr.iter().enumerate() {
        for &r in &by[b as usize] {
            let rhs = &g.rules[r as usize].1;
            let mut q = p;
            for (k, &x) in rhs.iter().enumerate() {
                if x as usize >= nt && rhs[k + 1..].iter().all(|s| nullable[*s as usize]) { inc[tid[&(q, x)] as usize].push(i as u32) }
                q = trans[q as usize][&x];
            }
            look.entry((q, r)).or_default().push(i as u32);
        }
    }
    digraph(&inc, &mut f); // Follow sets
    // tables
    let (mut actions, mut default, mut gotos) = (vec![], vec![], vec![]);
    let mut conflicts = vec![];
    for q in 0..trans.len() {
        let mut act: BTreeMap<u16, u16> = trans[q].range(..nt as u16).map(|(x, s)| (*x, (*s as u16) << 1 | 1)).collect();
        assert!(trans.len() < 1 << 15);
        for &r in &reds[q] {
            let mut la: Bits = [0; 12];
            if r == 0 { la[0] = 1 } else { for t in &look[&(q as u32, r)] { or(&mut la, &f[*t as usize]) } }
            for x in (0..nt).filter(|x| la[x / 64] >> (x % 64) & 1 == 1) {
                let red = r << 1;
                match act.get(&(x as u16)).copied() {
                    None => { act.insert(x as u16, red); }
                    Some(a) if a != ERR && a & 1 == 1 => match (g.rule_prec[r as usize], g.prec[x]) {
                        (Some(rp), Some((tp, assoc))) => if rp > tp || (rp == tp && assoc == 0) { act.insert(x as u16, red); }
                            else if rp == tp && assoc == 2 { act.insert(x as u16, ERR); },
                        _ => conflicts.push(format!("state {q}: shift/reduce on {} (rule for {})", g.syms[x], g.syms[g.rules[r as usize].0 as usize])),
                    },
                    Some(ERR) => {}
                    Some(_) => conflicts.push(format!("state {q}: reduce/reduce on {}", g.syms[x])),
                }
            }
        }
        // never default to accepting (action 0): that needs a real end of input
        // the commonest reduction becomes the default; it can delay but never hide an error
        let mut n: BTreeMap<u16, usize> = BTreeMap::new();
        for a in act.values().filter(|a| **a & 1 == 0 && **a != 0) { *n.entry(*a).or_default() += 1 }
        let d = n.into_iter().max_by_key(|x| x.1).map_or(ERR, |x| x.0);
        actions.push(act.into_iter().filter(|a| a.1 != d).collect());
        default.push(d);
        gotos.push(trans[q].range(nt as u16..).map(|(x, s)| (*x, *s as u16)).collect());
    }
    assert!(conflicts.is_empty(), "{} conflicts, gram.y promises none:\n{}", conflicts.len(), conflicts[..conflicts.len().min(20)].join("\n"));
    Tables { actions, default, gotos }
}

/// Tarjan's SCC, unioning sets along the relation.
fn digraph(rel: &[Vec<u32>], f: &mut [Bits]) {
    let n = rel.len();
    let mut num = vec![0u32; n];
    let mut stack = vec![];
    for x in 0..n {
        if num[x] != 0 { continue }
        let mut calls = vec![(x, 0usize, stack.len() as u32 + 1)];
        stack.push(x);
        num[x] = stack.len() as u32;
        while let Some(&mut (x, ref mut i, d)) = calls.last_mut() {
            if let Some(&y) = rel[x].get(*i) {
                let y = y as usize;
                if num[y] == 0 {
                    stack.push(y);
                    num[y] = stack.len() as u32;
                    calls.push((y, 0, stack.len() as u32));
                } else {
                    *i += 1;
                    num[x] = num[x].min(num[y]);
                    let v = f[y];
                    or(&mut f[x], &v);
                }
            } else {
                if num[x] == d {
                    let v = f[x];
                    loop { let y = stack.pop().unwrap(); num[y] = u32::MAX; f[y] = v; if y == x { break } }
                }
                calls.pop();
            }
        }
    }
}
