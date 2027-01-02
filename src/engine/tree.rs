//! A copy-on-write B-tree of rows, used for tables (ordered by row id) and indexes (ordered by
//! key, then row id).
//!
//! Cloning a tree is free and the copies share nodes; a change after that copies only the nodes
//! on its path. Every item has a number, its `hint`, that orders as the item does or is equal.
//! Nodes keep these side by side, so that a search mostly reads those and not the items.
use super::exec::Row;
use std::cmp::Ordering;
use std::mem::MaybeUninit;
use std::rc::Rc;

/// A row and its id. Indexes use `table::Keyed` instead.
pub type Entry = (Row, u64);
const CAP: usize = 64;

/// What a tree can hold.
pub trait Item: Clone {
    fn hint(&self) -> u64;
    /// Something that orders the same, kept in inner nodes to find the way.
    fn mark(&self) -> Self { self.clone() }
}
impl Item for Entry {
    fn hint(&self) -> u64 { self.1 }
    // only the id matters, and a second pointer would make the row look shared
    fn mark(&self) -> Entry { thread_local! { static NONE: Row = Rc::from([]) } (NONE.with(Rc::clone), self.1) }
}

/// Up to `CAP + 1` items in place, so that reading a node follows one pointer and not two.
#[repr(C)]
struct Arr<T> { n: usize, a: [MaybeUninit<T>; CAP + 1] }
impl<T> Arr<T> {
    fn new() -> Self { Arr { n: 0, a: [const { MaybeUninit::uninit() }; CAP + 1] } }
    fn push(&mut self, x: T) { self.a[self.n].write(x); self.n += 1 }
    fn insert(&mut self, i: usize, x: T) {
        assert!(i <= self.n && self.n <= CAP);
        // SAFETY: `i..n` is filled and there is room for one more after it
        unsafe { let p = self.a.as_mut_ptr().add(i); std::ptr::copy(p, p.add(1), self.n - i); (*p).write(x); }
        self.n += 1;
    }
    fn remove(&mut self, i: usize) -> T {
        assert!(i < self.n);
        self.n -= 1;
        // SAFETY: `i` was filled; what follows moves down over it
        unsafe { let p = self.a.as_mut_ptr().add(i); let x = (*p).assume_init_read(); std::ptr::copy(p.add(1), p, self.n - i); x }
    }
    fn split_off(&mut self, at: usize) -> Self {
        assert!(at <= self.n);
        let mut r = Self::new();
        r.n = self.n - at;
        self.n = at;
        // SAFETY: the items move to `r`, and `n` no longer counts them here
        unsafe { std::ptr::copy_nonoverlapping(self.a.as_ptr().add(at), r.a.as_mut_ptr(), r.n) }
        r
    }
    fn take(&mut self) -> Vec<T> {
        let mut v = Vec::with_capacity(self.n);
        // SAFETY: the items move to `v`, and `n` no longer counts them here
        unsafe { std::ptr::copy_nonoverlapping(self.a.as_ptr().cast(), v.as_mut_ptr(), self.n); v.set_len(std::mem::take(&mut self.n)) }
        v
    }
    fn append(&mut self, mut o: Self) {
        assert!(self.n + o.n <= CAP + 1);
        // SAFETY: as above, the other way round
        unsafe { std::ptr::copy_nonoverlapping(o.a.as_ptr(), self.a.as_mut_ptr().add(self.n), o.n) }
        self.n += std::mem::take(&mut o.n);
    }
}
impl<T> std::ops::Deref for Arr<T> {
    type Target = [T];
    // SAFETY: the first `n` are filled
    fn deref(&self) -> &[T] { unsafe { std::slice::from_raw_parts(self.a.as_ptr().cast(), self.n) } }
}
impl<T> std::ops::DerefMut for Arr<T> {
    // SAFETY: as above
    fn deref_mut(&mut self) -> &mut [T] { unsafe { std::slice::from_raw_parts_mut(self.a.as_mut_ptr().cast(), self.n) } }
}
impl<T> Drop for Arr<T> {
    // SAFETY: the first `n` are filled and nobody looks at them again
    fn drop(&mut self) { if std::mem::needs_drop::<T>() { unsafe { std::ptr::drop_in_place(&mut **self as *mut [T]) } } }
}
impl<T: Clone> Clone for Arr<T> { fn clone(&self) -> Self { self.iter().cloned().collect() } }
impl<T> FromIterator<T> for Arr<T> { fn from_iter<I: IntoIterator<Item = T>>(i: I) -> Self { let mut a = Self::new(); for x in i { a.push(x) } a } }

#[derive(Clone)]
#[repr(C)]
struct Node<E> { /** of the items, or of `seps` */ hints: Arr<u64>, body: Body<E> }
#[derive(Clone)]
#[repr(C)]
enum Body<E> {
    Leaf(Arr<E>),
    /// `seps[i]` is at most the first item of `kids[i]` and above everything before it; `seps[0]`
    /// is never read. `sizes[i]` counts the items below `kids[i]`.
    Inner { kids: Arr<Rc<Node<E>>>, sizes: Arr<usize>, seps: Vec<E> },
}
use Body::*;

/// `token` is shared by all copies, to tell whether there are any.
#[derive(Clone)]
pub struct Tree<E = Entry> { root: Option<Rc<Node<E>>>, len: usize, token: Rc<()> }
impl<E> Default for Tree<E> { fn default() -> Self { Tree { root: None, len: 0, token: Rc::new(()) } } }

/// Asks for the memory from `p` on to be brought closer, without waiting for it.
#[inline]
fn fetch<T>(p: *const T, lines: usize) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: a prefetch reads nothing and cannot fault; SSE is part of x86-64
    for i in 0..lines { unsafe { std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T0 }>(p.cast::<i8>().wrapping_add(i * 64)) } }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = (p, lines);
}
/// Goes through items whose rows are all over memory, asking for the next few rows ahead of time.
pub fn ahead<'a, E: Item + 'a, X>(mut it: impl Iterator<Item = &'a E>, row: impl Fn(&E) -> &Row, mut f: impl FnMut(&'a E) -> Result<(), X>) -> Result<(), X> {
    let Some(first) = it.next() else { return Ok(()) };
    let (mut next, mut wait) = ([first; 12], Some(first));
    loop {
        let mut n = 0;
        for x in it.by_ref().take(next.len()) { fetch(Rc::as_ptr(row(x)).cast::<u8>().wrapping_sub(16), 2); next[n] = x; n += 1 }
        // the very first item has waited for its successors
        if let Some(x) = wait.take() { f(x)? }
        for x in &next[..n] { f(x)? }
        if n < next.len() { return Ok(()) }
    }
}
/// Lets go of many rows, which are all over memory.
pub fn release(mut rows: Vec<Entry>) {
    let none = Row::from([]);
    for i in 0..rows.len() {
        if let Some(x) = rows.get(i + 12) { fetch(Rc::as_ptr(&x.0).cast::<u8>().wrapping_sub(16), 2) }
        rows[i].0 = none.clone();
    }
}
/// A place in a node to look at first. Anything will do; a good one saves time.
type Guess = usize;
/// How many hints are below `h`. Looks first at the guess, then where `h` would be if the hints
/// were evenly spaced, which for keys that count up is the right place.
#[inline]
fn below(v: &[u64], h: u64, g: Guess) -> usize {
    if g < v.len() && v[g] >= h && (g == 0 || v[g - 1] < h) { return g }
    spread(v, h)
}
fn spread(v: &[u64], h: u64) -> usize {
    let (Some(a), Some(z)) = (v.first(), v.last()) else { return 0 };
    if h <= *a { return 0 }
    if h > *z { return v.len() }
    // so `a < h <= z`, and the answer is from 1 to `len - 1`
    let g = part(h - a, z - a, v.len() - 1).clamp(1, v.len() - 1);
    if v[g] >= h { if v[g - 1] < h { g } else { v[..g].partition_point(|x| *x < h) } }
    else if v[g + 1] >= h { g + 1 } else { g + 1 + v[g + 1..].partition_point(|x| *x < h) }
}
/// About `n * a / b`. The differences are halved to fit `i64`, which converts faster.
#[inline]
fn part(a: u64, b: u64, n: usize) -> usize { ((a >> 1) as i64 as f64 / ((b >> 1) + 1) as i64 as f64 * n as f64) as i64 as usize }
/// Where `h` probably is in child `i`, going by where the child starts and ends. If that is a
/// leaf, starts bringing in what a look there will read, `more` lines on for who wants to change it.
#[inline]
fn aim<E>(hints: &[u64], kids: &[Rc<Node<E>>], sizes: &[usize], i: usize, h: u64, more: usize) -> Guess {
    let n = sizes[i];
    if n > CAP { return usize::MAX }
    let g = match (hints.get(i), hints.get(i + 1)) { (Some(a), Some(z)) if i > 0 && *a <= h && h <= *z => part(h - a, z - a, n).min(n - 1), _ => n - 1 };
    let p = Rc::as_ptr(&kids[i]);
    fetch(p.cast::<u64>().wrapping_sub(2), 1);
    fetch(p.cast::<u64>().wrapping_add(1 + g), 1 + more);
    // the items follow the hints, a tag and a count; were that wrong, it would only be slower
    fetch(p.cast::<u8>().wrapping_add(std::mem::offset_of!(Node<E>, body) + 16).cast::<E>().wrapping_add(g), 1 + more);
    g
}
/// How many leading items satisfy `f`, which those with a hint below `h.0` do and those above
/// `h.1` do not.
#[inline]
fn rank<E>(hints: &[u64], items: &[E], (lo, hi): (u64, u64), g: Guess, f: impl Fn(&E) -> bool) -> usize {
    let i = below(hints, lo, g);
    if hints.get(i).is_none_or(|x| *x > hi) { return i }
    // usually there are few; look nearby before going far
    let near = hints[i..].iter().take(4).take_while(|x| **x <= hi).count();
    let ties = if near < 4 { near } else { 4 + hints[i + 4..].partition_point(|x| *x <= hi) };
    i + items[i..i + ties].partition_point(f)
}

impl<E: Item> Node<E> {
    fn leaf(v: Arr<E>) -> Rc<Self> { Rc::new(Node { hints: v.iter().map(E::hint).collect(), body: Leaf(v) }) }
    fn width(&self) -> usize { self.hints.len() }
    fn count(&self) -> usize { match &self.body { Leaf(v) => v.len(), Inner { sizes, .. } => sizes.iter().sum() } }
    /// Adds an item; if the node overflows, returns its new right sibling and where that starts.
    fn insert(&mut self, h: u64, g: Guess, x: E, cmp: &impl Fn(&E, &E) -> Ordering) -> Option<(E, Rc<Node<E>>)> {
        match &mut self.body {
            Leaf(v) => {
                let i = rank(&self.hints, v, (h, h), g, |y| cmp(y, &x).is_lt());
                v.insert(i, x);
                self.hints.insert(i, h);
                if v.len() <= CAP { return None }
                // appending leaves full nodes behind, anything else splits in half
                let at = if i == CAP { CAP } else { CAP / 2 };
                let r = v.split_off(at);
                Some((r[0].mark(), Rc::new(Node { hints: self.hints.split_off(at), body: Leaf(r) })))
            }
            Inner { seps, kids, sizes } => {
                let i = rank(&self.hints[1..], &seps[1..], (h, h), usize::MAX, |y| cmp(y, &x).is_le());
                let g = aim(&self.hints, kids, sizes, i, h, 2);
                sizes[i] += 1;
                let (sep, new) = Rc::make_mut(&mut kids[i]).insert(h, g, x, cmp)?;
                let n = new.count();
                sizes[i] -= n;
                self.hints.insert(i + 1, sep.hint());
                seps.insert(i + 1, sep);
                kids.insert(i + 1, new);
                sizes.insert(i + 1, n);
                if kids.len() <= CAP { return None }
                let at = if i + 1 == CAP { CAP } else { CAP / 2 };
                let right = seps.split_off(at);
                Some((right[0].clone(), Rc::new(Node { hints: self.hints.split_off(at), body: Inner { seps: right, kids: kids.split_off(at), sizes: sizes.split_off(at) } })))
            }
        }
    }
    fn remove(&mut self, h: u64, g: Guess, x: &E, cmp: &impl Fn(&E, &E) -> Ordering) -> Option<E> {
        match &mut self.body {
            Leaf(v) => {
                let i = rank(&self.hints, v, (h, h), g, |y| cmp(y, x).is_lt());
                if self.hints.get(i) != Some(&h) || cmp(&v[i], x).is_ne() { return None }
                self.hints.remove(i);
                Some(v.remove(i))
            }
            Inner { seps, kids, sizes } => {
                let i = rank(&self.hints[1..], &seps[1..], (h, h), usize::MAX, |y| cmp(y, x).is_le());
                let g = aim(&self.hints, kids, sizes, i, h, 2);
                let gone = Rc::make_mut(&mut kids[i]).remove(h, g, x, cmp)?;
                sizes[i] -= 1;
                if sizes[i] == 0 { self.hints.remove(i); seps.remove(i); kids.remove(i); sizes.remove(i); return Some(gone) }
                if kids[i].width() >= CAP / 4 { return Some(gone) }
                // merge a thin node with a neighbour that has room
                let Some(l) = [i.checked_sub(1), Some(i)].into_iter().flatten().find(|l| *l + 1 < kids.len() && kids[*l].width() + kids[*l + 1].width() <= CAP * 3 / 4) else { return Some(gone) };
                self.hints.remove(l + 1);
                let (sep, right) = (seps.remove(l + 1), kids.remove(l + 1));
                sizes[l] += sizes.remove(l + 1);
                Rc::make_mut(&mut kids[l]).join(sep, right);
                Some(gone)
            }
        }
    }
    /// Moves the items that `f` picks to `out`, and returns how many items stay.
    fn extract(&mut self, f: &mut impl FnMut(&E) -> bool, out: &mut Vec<E>) -> usize {
        match &mut self.body {
            Leaf(v) => {
                let hints = &mut self.hints;
                let (n, mut keep) = (v.len(), 0);
                // if `f` panics, leak rather than drop an item twice
                v.n = 0;
                for i in 0..n {
                    // SAFETY: the first `n` were filled, and each is moved once
                    let x = unsafe { v.a[i].assume_init_read() };
                    if f(&x) { out.push(x) } else { v.a[keep].write(x); hints[keep] = hints[i]; keep += 1 }
                }
                (v.n, hints.n) = (keep, keep);
                keep
            }
            Inner { seps, kids, sizes } => {
                let old = (std::mem::take(seps), kids.take(), sizes.take());
                self.hints.n = 0;
                for ((sep, mut kid), size) in old.0.into_iter().zip(old.1).zip(old.2) {
                    // a shared node is copied only if something in it goes
                    let left = Rc::make_mut(&mut kid).extract(f, out);
                    debug_assert!(left <= size);
                    if left == 0 { continue }
                    if let Some(last) = kids.last_mut().filter(|k| k.width() + kid.width() <= CAP) {
                        Rc::make_mut(last).join(sep, kid);
                        *sizes.last_mut().unwrap() += left;
                    } else { self.hints.push(sep.hint()); seps.push(sep); kids.push(kid); sizes.push(left) }
                }
                sizes.iter().sum()
            }
        }
    }
    /// Appends the contents of the next node, which starts at `sep`.
    fn join(&mut self, sep: E, right: Rc<Node<E>>) {
        let n = self.width();
        let right = Rc::unwrap_or_clone(right);
        self.hints.append(right.hints);
        match (&mut self.body, right.body) {
            (Leaf(a), Leaf(b)) => a.append(b),
            (Inner { seps: a, kids: k, sizes: s }, Inner { seps: mut b, kids: l, sizes: t }) => { self.hints[n] = sep.hint(); b[0] = sep; a.extend(b); k.append(l); s.append(t) }
            _ => unreachable!("leaves are all at one depth"),
        }
    }
    fn walk(&mut self, f: &mut impl FnMut(&mut E)) {
        match &mut self.body { Leaf(v) => v.iter_mut().for_each(f), Inner { kids, .. } => for k in kids.iter_mut() { Rc::make_mut(k).walk(f) } }
    }
}

impl<E: Item> Tree<E> {
    pub fn len(&self) -> usize { self.len }
    pub fn is_empty(&self) -> bool { self.len == 0 }
    /// Is it the very same snapshot?
    pub fn same(&self, o: &Tree<E>) -> bool { match (&self.root, &o.root) { (Some(a), Some(b)) => Rc::ptr_eq(a, b), (None, None) => true, _ => false } }
    /// Is there no copy that could share nodes with this one?
    pub fn alone(&self) -> bool { Rc::strong_count(&self.token) == 1 }

    pub fn insert(&mut self, x: E, cmp: impl Fn(&E, &E) -> Ordering) {
        self.len += 1;
        let Some(root) = &mut self.root else { self.root = Some(Node::leaf([x].into_iter().collect())); return };
        if let Some((sep, right)) = Rc::make_mut(root).insert(x.hint(), usize::MAX, x, &cmp) {
            let (n, left) = (right.count(), root.clone());
            self.root = Some(Rc::new(Node { hints: [sep.hint(); 2].into_iter().collect(), body: Inner { seps: vec![sep.clone(), sep], kids: [left, right].into_iter().collect(), sizes: [self.len - n, n].into_iter().collect() } }));
        }
    }
    pub fn remove(&mut self, x: &E, cmp: impl Fn(&E, &E) -> Ordering) -> Option<E> {
        let root = self.root.as_mut()?;
        let gone = Rc::make_mut(root).remove(x.hint(), usize::MAX, x, &cmp)?;
        self.len -= 1;
        if self.len == 0 { self.root = None; return Some(gone) }
        self.trim();
        Some(gone)
    }
    /// Drops root nodes with one child.
    fn trim(&mut self) { while let Some(Inner { kids, .. }) = self.root.as_ref().map(|r| &r.body) { if kids.len() != 1 { break } let k = kids[0].clone(); self.root = Some(k) } }
    /// Replaces the item that compares equal, returning the old one.
    pub fn set(&mut self, x: E, cmp: impl Fn(&E, &E) -> Ordering) -> Option<E> { let y = self.find_mut(x.hint(), |y| cmp(y, &x))?; Some(std::mem::replace(y, x)) }

    /// Moves the items that `f` picks out of the tree.
    pub fn extract(&mut self, mut f: impl FnMut(&E) -> bool) -> Vec<E> {
        let mut out = vec![];
        if let Some(root) = &mut self.root {
            self.len = Rc::make_mut(root).extract(&mut f, &mut out);
            if self.len == 0 { self.root = None }
            self.trim();
        }
        out
    }
    /// Lets `f` change every item, in order, in ways that do not move it.
    pub fn walk(&mut self, mut f: impl FnMut(&mut E)) { if let Some(r) = &mut self.root { Rc::make_mut(r).walk(&mut f) } }
    /// The item that `at` calls equal, to be changed in ways that do not move it. `h` is its hint.
    pub fn find_mut(&mut self, h: u64, at: impl Fn(&E) -> Ordering) -> Option<&mut E> {
        let (mut node, mut g) = (Rc::make_mut(self.root.as_mut()?), usize::MAX);
        loop {
            match &mut node.body {
                Leaf(v) => { let i = rank(&node.hints, v, (h, h), g, |y| at(y).is_lt()); return v.get_mut(i).filter(|y| at(y).is_eq()) }
                Inner { seps, kids, sizes } => { let i = rank(&node.hints[1..], &seps[1..], (h, h), usize::MAX, |y| at(y).is_le()); g = aim(&node.hints, kids, sizes, i, h, 1); node = Rc::make_mut(&mut kids[i]) }
            }
        }
    }
    /// Starts bringing in the leaf for this hint. Doing that for several trees before changing
    /// any lets the waits for memory overlap.
    pub fn hurry(&self, h: u64) {
        let Some(mut node) = self.root.as_ref() else { return };
        while let Inner { kids, sizes, .. } = &node.body {
            let i = below(&node.hints[1..], h, usize::MAX);
            if aim(&node.hints, kids, sizes, i, h, 2) != usize::MAX { fetch(Rc::as_ptr(&kids[i]).cast::<u8>(), 9); return }
            node = &kids[i];
        }
    }
    /// Gives the item that `at` calls equal a new hint with `f`, if it clearly stays where it is.
    pub fn nudge(&mut self, h: u64, at: impl Fn(&E) -> Ordering, new: u64, f: impl FnOnce(&mut E)) -> bool {
        let Some(root) = self.root.as_mut() else { return false };
        let (mut node, mut g) = (Rc::make_mut(root), usize::MAX);
        loop {
            match &mut node.body {
                Leaf(v) => {
                    let i = rank(&node.hints, v, (h, h), g, |y| at(y).is_lt());
                    if i == 0 || i + 1 >= v.len() || at(&v[i]).is_ne() || node.hints[i - 1] >= new || node.hints[i + 1] <= new { return false }
                    node.hints[i] = new;
                    f(&mut v[i]);
                    return true;
                }
                Inner { seps, kids, sizes } => { let i = rank(&node.hints[1..], &seps[1..], (h, h), usize::MAX, |y| at(y).is_le()); g = aim(&node.hints, kids, sizes, i, h, 1); node = Rc::make_mut(&mut kids[i]) }
            }
        }
    }
    /// How many leading items satisfy `f`. It is asked only about items with a hint from `h.0` to
    /// `h.1`, and must be true up to some point and false after; lower hints count as true, higher
    /// as false.
    pub fn rank(&self, h: (u64, u64), f: impl Fn(&E) -> bool) -> usize {
        let (mut n, mut g, Some(mut node)) = (0, usize::MAX, self.root.as_deref()) else { return 0 };
        loop {
            match &node.body {
                Leaf(v) => return n + rank(&node.hints, v, h, g, &f),
                Inner { seps, kids, sizes } => { let i = rank(&node.hints[1..], &seps[1..], h, usize::MAX, &f); n += sizes[..i].iter().sum::<usize>(); g = aim(&node.hints, kids, sizes, i, h.0, 0); node = &kids[i] }
            }
        }
    }
    /// The items from the first for which `f` is false; `h` and `f` are as for `rank`.
    pub fn from(&self, h: (u64, u64), f: impl Fn(&E) -> bool) -> Iter<'_, E> {
        let mut it = Iter::new(self.len, false);
        let (Some(mut node), mut g) = (self.root.as_deref(), usize::MAX) else { return it };
        loop {
            match &node.body {
                Leaf(v) => { it.leaf = v[rank(&node.hints, v, h, g, &f)..].iter(); return it }
                Inner { seps, kids, sizes } => { let i = rank(&node.hints[1..], &seps[1..], h, usize::MAX, &f); g = aim(&node.hints, kids, sizes, i, h.0, 1); it.down(&kids[i + 1..]); node = &kids[i] }
            }
        }
    }
    /// The first of those.
    pub fn after(&self, h: (u64, u64), f: impl Fn(&E) -> bool) -> Option<&E> {
        // if the leaf has none, it is the first of the next subtree
        let (mut next, mut node, mut g) = (None, self.root.as_deref()?, usize::MAX);
        loop {
            match &node.body {
                Leaf(v) => if let Some(x) = v.get(rank(&node.hints, v, h, g, &f)) { return Some(x) } else { break },
                Inner { seps, kids, sizes } => { let i = rank(&node.hints[1..], &seps[1..], h, usize::MAX, &f); g = aim(&node.hints, kids, sizes, i, h.0, 0); next = kids.get(i + 1).or(next); node = &kids[i] }
            }
        }
        node = next?;
        loop { match &node.body { Leaf(v) => return v.first(), Inner { kids, .. } => node = &kids[0] } }
    }
    /// The items at positions `a..b`.
    pub fn range(&self, a: usize, b: usize) -> Iter<'_, E> {
        let b = b.min(self.len);
        let mut it = Iter::new(b.saturating_sub(a), true);
        let (Some(mut node), true) = (self.root.as_deref(), a < b) else { return it };
        let mut at = a;
        loop {
            match &node.body {
                Leaf(v) => { it.leaf = v[at..].iter(); return it }
                Inner { kids, sizes, .. } => {
                    let mut i = 0;
                    while at >= sizes[i] { at -= sizes[i]; i += 1 }
                    it.down(&kids[i + 1..]);
                    node = &kids[i];
                }
            }
        }
    }
    pub fn iter(&self) -> Iter<'_, E> { self.range(0, self.len) }
    pub fn last(&self) -> Option<&E> {
        let mut node = self.root.as_deref()?;
        loop { match &node.body { Leaf(v) => return v.last(), Inner { kids, .. } => node = kids.last()? } }
    }
    /// Builds a tree from items already in order.
    pub fn from_sorted(v: Vec<E>) -> Tree<E> {
        let len = v.len();
        let mut level: Vec<(E, usize, Rc<Node<E>>)> = Vec::with_capacity(len / CAP + 1);
        let mut it = v.into_iter().peekable();
        while it.peek().is_some() { let c: Arr<E> = it.by_ref().take(CAP).collect(); level.push((c[0].mark(), c.len(), Node::leaf(c))) }
        while level.len() > 1 {
            let mut up = vec![];
            let mut it = level.into_iter().peekable();
            while it.peek().is_some() {
                let (mut seps, mut kids, mut sizes) = (vec![], Arr::new(), Arr::new());
                for (s, n, k) in it.by_ref().take(CAP) { seps.push(s); sizes.push(n); kids.push(k) }
                up.push((seps[0].clone(), sizes.iter().sum(), Rc::new(Node { hints: seps.iter().map(E::hint).collect(), body: Inner { seps, kids, sizes } })));
            }
            level = up;
        }
        Tree { root: level.pop().map(|l| l.2), len, ..Tree::default() }
    }
}
impl Tree { pub fn rows(&self) -> impl Iterator<Item = &Row> { self.iter().map(|x| &x.0) } }
impl<E: Item + std::fmt::Debug> std::fmt::Debug for Tree<E> { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.debug_list().entries(self.iter()).finish() } }

/// `up` holds the nodes still to visit at each level above; no tree gets near ten levels.
pub struct Iter<'a, E> { leaf: std::slice::Iter<'a, E>, left: usize, /** is `left` exact? */ sure: bool, depth: usize, up: [&'a [Rc<Node<E>>]; 10] }
impl<'a, E> Iter<'a, E> {
    fn new(left: usize, sure: bool) -> Self { Iter { leaf: [].iter(), left, sure, depth: 0, up: [&[]; 10] } }
    fn down(&mut self, rest: &'a [Rc<Node<E>>]) { self.up[self.depth] = rest; self.depth += 1 }
    #[inline(never)]
    fn leap(&mut self) -> Option<&'a E> {
        loop {
            let Some(l) = self.depth.checked_sub(1) else { self.left = 0; return None };
            let Some((k, rest)) = self.up[l].split_first() else { self.depth -= 1; continue };
            self.up[l] = rest;
            match &k.body { Leaf(v) => { self.leaf = v.iter(); if let Some(x) = self.leaf.next() { self.left -= 1; return Some(x) } } Inner { kids, .. } => self.down(kids) }
        }
    }
}
impl<'a, E> Iterator for Iter<'a, E> {
    type Item = &'a E;
    #[inline]
    fn next(&mut self) -> Option<&'a E> {
        if self.left == 0 { return None }
        if let Some(x) = self.leaf.next() { self.left -= 1; return Some(x) }
        self.leap()
    }
    fn size_hint(&self) -> (usize, Option<usize>) { (if self.sure { self.left } else { 0 }, Some(self.left)) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::Value;
    use std::collections::BTreeMap;

    fn valid(n: &Node<Entry>, depth: usize, root: bool) -> usize {
        match &n.body {
            Leaf(v) => { assert!(!v.is_empty() && v.len() <= CAP && v.iter().map(Item::hint).eq(n.hints.iter().copied())); depth }
            Inner { seps, kids, sizes } => {
                assert!(kids.len() <= CAP && (kids.len() > 1 || !root) && kids.len() == seps.len() && kids.len() == sizes.len());
                assert!(seps.iter().map(Item::hint).eq(n.hints.iter().copied()));
                let d: Vec<usize> = kids.iter().zip(sizes.iter()).map(|(k, s)| { assert_eq!(k.count(), *s); valid(k, depth + 1, false) }).collect();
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
        let (mut t, mut m) = (Tree::<Entry>::default(), BTreeMap::new());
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
            if i % 1777 == 0 {
                let (a, b) = (r(7) + 1, r(7));
                let gone = t.extract(|y| y.1 % a == b);
                assert!(gone.iter().map(|y| y.1).eq(m.keys().copied().filter(|y| y % a == b)));
                m.retain(|y, _| y % a != b);
                t.walk(|y| y.0 = row(y.0[0].int() + 1));
                m.values_mut().for_each(|v| *v += 1);
                if let Some((&k, v)) = m.iter_mut().nth(r(50) as usize) { t.find_mut(k, |y| y.1.cmp(&k)).unwrap().0 = row(-5); *v = -5 }
                assert!(t.find_mut(u64::MAX, |y| y.1.cmp(&u64::MAX)).is_none());
                assert!(t.iter().map(|y| (y.1, y.0[0].int())).eq(m.iter().map(|(a, b)| (*a, *b))));
                if let Some(n) = &t.root { valid(n, 0, true); }
            }
            assert_eq!(t.len(), m.len());
            if i % 97 == 0 {
                assert_eq!(t.rank((k, k), |y| y.1 < k), m.range(..k).count());
                assert_eq!(t.after((k, k), |y| y.1 < k).map(|y| y.1), m.range(k..).next().map(|y| *y.0));
                assert!(t.from((k, k), |y| y.1 < k).map(|y| y.1).eq(m.range(k..).map(|y| *y.0)));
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
