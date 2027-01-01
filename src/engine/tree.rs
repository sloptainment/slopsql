//! A copy-on-write B-tree of rows, used for tables (ordered by row id) and indexes (ordered by
//! key, then row id).
//!
//! Cloning a tree is free and the copies share nodes, so every transaction, savepoint and
//! statement can keep a snapshot, and a change after that copies only the nodes on its path.
use super::exec::Row;
use std::cmp::Ordering;
use std::rc::Rc;

pub type Entry = (Row, u64);
const CAP: usize = 32;

#[derive(Clone)]
enum Node {
    Leaf(Vec<Entry>),
    /// `seps[i]` is at most the first item of `kids[i]` and above everything before it; `seps[0]`
    /// is never read. `sizes[i]` counts the items below `kids[i]`.
    Inner { seps: Vec<Entry>, kids: Vec<Rc<Node>>, sizes: Vec<usize> },
}
use Node::*;

#[derive(Clone, Default)]
pub struct Tree { root: Option<Rc<Node>>, len: usize }

impl Node {
    fn width(&self) -> usize { match self { Leaf(v) => v.len(), Inner { kids, .. } => kids.len() } }
    fn count(&self) -> usize { match self { Leaf(v) => v.len(), Inner { sizes, .. } => sizes.iter().sum() } }
    /// Adds an item; if the node overflows, returns its new right sibling and where that starts.
    fn insert(&mut self, x: Entry, cmp: &impl Fn(&Entry, &Entry) -> Ordering) -> Option<(Entry, Rc<Node>)> {
        match self {
            Leaf(v) => {
                let i = v.partition_point(|y| cmp(y, &x).is_lt());
                v.insert(i, x);
                if v.len() <= CAP { return None }
                // appending leaves full nodes behind, anything else splits in half
                let r = v.split_off(if i == CAP { CAP } else { CAP / 2 });
                Some((r[0].clone(), Rc::new(Leaf(r))))
            }
            Inner { seps, kids, sizes } => {
                let i = seps[1..].partition_point(|y| cmp(y, &x).is_le());
                sizes[i] += 1;
                let (sep, new) = Rc::make_mut(&mut kids[i]).insert(x, cmp)?;
                let n = new.count();
                sizes[i] -= n;
                seps.insert(i + 1, sep);
                kids.insert(i + 1, new);
                sizes.insert(i + 1, n);
                if kids.len() <= CAP { return None }
                let at = if i + 1 == CAP { CAP } else { CAP / 2 };
                let r = Inner { seps: seps.split_off(at), kids: kids.split_off(at), sizes: sizes.split_off(at) };
                let Inner { seps: s, .. } = &r else { unreachable!() };
                Some((s[0].clone(), Rc::new(r)))
            }
        }
    }
    fn remove(&mut self, x: &Entry, cmp: &impl Fn(&Entry, &Entry) -> Ordering) -> Option<Entry> {
        match self {
            Leaf(v) => { let i = v.binary_search_by(|y| cmp(y, x)).ok()?; Some(v.remove(i)) }
            Inner { seps, kids, sizes } => {
                let i = seps[1..].partition_point(|y| cmp(y, x).is_le());
                let gone = Rc::make_mut(&mut kids[i]).remove(x, cmp)?;
                sizes[i] -= 1;
                if sizes[i] == 0 { seps.remove(i); kids.remove(i); sizes.remove(i); return Some(gone) }
                if kids[i].width() >= CAP / 4 { return Some(gone) }
                // merge a thin node with a neighbour that has room
                let Some(l) = [i.checked_sub(1), Some(i)].into_iter().flatten().find(|l| *l + 1 < kids.len() && kids[*l].width() + kids[*l + 1].width() <= CAP * 3 / 4) else { return Some(gone) };
                let (sep, right) = (seps.remove(l + 1), kids.remove(l + 1));
                sizes[l] += sizes.remove(l + 1);
                match (Rc::make_mut(&mut kids[l]), Rc::unwrap_or_clone(right)) {
                    (Leaf(a), Leaf(b)) => a.extend(b),
                    (Inner { seps: a, kids: k, sizes: s }, Inner { seps: mut b, kids: l, sizes: t }) => { b[0] = sep; a.extend(b); k.extend(l); s.extend(t) }
                    _ => unreachable!("leaves are all at one depth"),
                }
                Some(gone)
            }
        }
    }
    fn set(&mut self, x: Entry, cmp: &impl Fn(&Entry, &Entry) -> Ordering) -> Option<Entry> {
        match self {
            Leaf(v) => { let i = v.binary_search_by(|y| cmp(y, &x)).ok()?; Some(std::mem::replace(&mut v[i], x)) }
            Inner { seps, kids, .. } => { let i = seps[1..].partition_point(|y| cmp(y, &x).is_le()); Rc::make_mut(&mut kids[i]).set(x, cmp) }
        }
    }
}

impl Tree {
    pub fn len(&self) -> usize { self.len }
    pub fn is_empty(&self) -> bool { self.len == 0 }
    /// Is it the very same snapshot?
    pub fn same(&self, o: &Tree) -> bool { match (&self.root, &o.root) { (Some(a), Some(b)) => Rc::ptr_eq(a, b), (None, None) => true, _ => false } }

    pub fn insert(&mut self, x: Entry, cmp: impl Fn(&Entry, &Entry) -> Ordering) {
        self.len += 1;
        let Some(root) = &mut self.root else { self.root = Some(Rc::new(Leaf(vec![x]))); return };
        if let Some((sep, right)) = Rc::make_mut(root).insert(x, &cmp) {
            let (n, left) = (right.count(), root.clone());
            self.root = Some(Rc::new(Inner { seps: vec![sep.clone(), sep], kids: vec![left, right], sizes: vec![self.len - n, n] }));
        }
    }
    pub fn remove(&mut self, x: &Entry, cmp: impl Fn(&Entry, &Entry) -> Ordering) -> Option<Entry> {
        let root = self.root.as_mut()?;
        let gone = Rc::make_mut(root).remove(x, &cmp)?;
        self.len -= 1;
        if self.len == 0 { self.root = None; return Some(gone) }
        while let Inner { kids, .. } = &**root { if kids.len() > 1 { break } let k = kids[0].clone(); *root = k }
        Some(gone)
    }
    /// Replaces the item that compares equal, returning the old one.
    pub fn set(&mut self, x: Entry, cmp: impl Fn(&Entry, &Entry) -> Ordering) -> Option<Entry> { Rc::make_mut(self.root.as_mut()?).set(x, &cmp) }

    /// How many leading items satisfy `f`, which must be true up to some point and false after.
    pub fn rank(&self, f: impl Fn(&Entry) -> bool) -> usize {
        let (mut n, Some(mut node)) = (0, self.root.as_deref()) else { return 0 };
        loop {
            match node {
                Leaf(v) => return n + v.partition_point(&f),
                Inner { seps, kids, sizes } => { let i = seps[1..].partition_point(&f); n += sizes[..i].iter().sum::<usize>(); node = &kids[i] }
            }
        }
    }
    /// The first item for which `f` is false; as for `rank`, it must be true up to some point.
    pub fn after(&self, f: impl Fn(&Entry) -> bool) -> Option<&Entry> {
        // if the leaf has none, it is the first of the next subtree
        let (mut next, mut node) = (None, self.root.as_deref()?);
        loop {
            match node {
                Leaf(v) => if let Some(x) = v.get(v.partition_point(&f)) { return Some(x) } else { break },
                Inner { seps, kids, .. } => { let i = seps[1..].partition_point(&f); next = kids.get(i + 1).or(next); node = &kids[i] }
            }
        }
        node = next?;
        loop { match node { Leaf(v) => return v.first(), Inner { kids, .. } => node = &kids[0] } }
    }
    /// The items at positions `a..b`.
    pub fn range(&self, a: usize, b: usize) -> Iter<'_> {
        let b = b.min(self.len);
        let mut it = Iter { stack: vec![], leaf: [].iter(), left: b.saturating_sub(a) };
        let (Some(mut node), true) = (self.root.as_deref(), a < b) else { return it };
        let mut at = a;
        loop {
            match node {
                Leaf(v) => { it.leaf = v[at..].iter(); return it }
                Inner { kids, sizes, .. } => {
                    let mut i = 0;
                    while at >= sizes[i] { at -= sizes[i]; i += 1 }
                    it.stack.push(kids[i + 1..].iter());
                    node = &kids[i];
                }
            }
        }
    }
    pub fn iter(&self) -> Iter<'_> { self.range(0, self.len) }
    pub fn rows(&self) -> impl Iterator<Item = &Row> { self.iter().map(|x| &x.0) }
    pub fn last(&self) -> Option<&Entry> {
        let mut node = self.root.as_deref()?;
        loop { match node { Leaf(v) => return v.last(), Inner { kids, .. } => node = kids.last()? } }
    }
    /// Builds a tree from items already in order.
    pub fn from_sorted(v: Vec<Entry>) -> Tree {
        let len = v.len();
        let mut level: Vec<(Entry, usize, Rc<Node>)> = vec![];
        let mut it = v.into_iter().peekable();
        while it.peek().is_some() { let c: Vec<Entry> = it.by_ref().take(CAP).collect(); level.push((c[0].clone(), c.len(), Rc::new(Leaf(c)))) }
        while level.len() > 1 {
            let mut up = vec![];
            let mut it = level.into_iter().peekable();
            while it.peek().is_some() {
                let (mut seps, mut kids, mut sizes) = (vec![], vec![], vec![]);
                for (s, n, k) in it.by_ref().take(CAP) { seps.push(s); sizes.push(n); kids.push(k) }
                up.push((seps[0].clone(), sizes.iter().sum(), Rc::new(Inner { seps, kids, sizes })));
            }
            level = up;
        }
        Tree { root: level.pop().map(|l| l.2), len }
    }
}
impl std::fmt::Debug for Tree { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.debug_list().entries(self.iter()).finish() } }

pub struct Iter<'a> { stack: Vec<std::slice::Iter<'a, Rc<Node>>>, leaf: std::slice::Iter<'a, Entry>, left: usize }
impl<'a> Iterator for Iter<'a> {
    type Item = &'a Entry;
    fn next(&mut self) -> Option<&'a Entry> {
        if self.left == 0 { return None }
        loop {
            if let Some(x) = self.leaf.next() { self.left -= 1; return Some(x) }
            let Some(k) = self.stack.last_mut()?.next() else { self.stack.pop(); continue };
            match &**k { Leaf(v) => self.leaf = v.iter(), Inner { kids, .. } => self.stack.push(kids.iter()) }
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) { (self.left, Some(self.left)) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::Value;
    use std::collections::BTreeMap;

    fn valid(n: &Node, depth: usize, root: bool) -> usize {
        match n {
            Leaf(v) => { assert!(!v.is_empty() && v.len() <= CAP); depth }
            Inner { seps, kids, sizes } => {
                assert!(kids.len() <= CAP && (kids.len() > 1 || !root) && kids.len() == seps.len() && kids.len() == sizes.len());
                let d: Vec<usize> = kids.iter().zip(sizes).map(|(k, s)| { assert_eq!(k.count(), *s); valid(k, depth + 1, false) }).collect();
                assert!(d.iter().all(|x| *x == d[0]));
                d[0]
            }
        }
    }
    #[test]
    fn agrees_with_std() {
        let cmp = |a: &Entry, b: &Entry| a.1.cmp(&b.1);
        let row = |i: i64| -> Row { Rc::from([Value::Int(i)]) };
        let mut x = 88172645463325252u64;
        let mut r = |n: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; (x >> 9) % n };
        let (mut t, mut m) = (Tree::default(), BTreeMap::new());
        let mut old: Vec<(Tree, BTreeMap<u64, i64>)> = vec![];
        for i in 0..60_000i64 {
            // grow, shrink, grow, empty
            let grow = [8, 2, 8, 0][(i / 15_000) as usize];
            let k = if r(5) == 0 { m.len() as u64 + 4000 } else { r(4000) };
            let have = m.contains_key(&k);
            if r(10) < grow {
                if have { assert!(t.set((row(i), k), cmp).is_some()) } else { t.insert((row(i), k), cmp) }
                m.insert(k, i);
            } else { assert_eq!(t.remove(&(row(0), k), cmp).is_some(), m.remove(&k).is_some()) }
            if i % 500 == 0 { old.push((t.clone(), m.clone())) }
            assert_eq!(t.len(), m.len());
            if i % 97 == 0 {
                assert_eq!(t.rank(|y| y.1 < k), m.range(..k).count());
                assert_eq!(t.after(|y| y.1 < k).map(|y| y.1), m.range(k..).next().map(|y| *y.0));
                let (a, b) = (r(m.len() as u64 + 1) as usize, r(m.len() as u64 + 9) as usize);
                assert!(t.range(a, b).map(|y| y.1).eq(m.keys().copied().skip(a).take(b.saturating_sub(a))));
                assert_eq!(t.last().map(|y| y.1), m.keys().last().copied());
                if let Some(n) = &t.root { valid(n, 0, true); }
            }
        }
        // snapshots did not change under later writes
        for (t, m) in old {
            let v: Vec<Entry> = t.iter().cloned().collect();
            assert!(v.iter().map(|y| (y.1, y.0[0].int())).eq(m.into_iter()));
            let u = Tree::from_sorted(v);
            assert!(u.iter().map(|y| y.1).eq(t.iter().map(|y| y.1)));
            if let Some(n) = &u.root { valid(n, 0, false); }
        }
    }
}
