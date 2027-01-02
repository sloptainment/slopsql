//! SQLite's b-trees. Tables keep their rows in the leaves, by row id. Indexes keep keys, each
//! ending in a row id, in all nodes.
//!
//! Nodes are kept apart as cells while they are in use, and laid out as pages again on commit.
use super::pager::{be, put, File};
use super::record::{compare_start, put_varint, varint, Cell, Part};
use super::{corrupt, Error, Res};
use std::cmp::Ordering;
use std::rc::Rc;

/// A cell without its left child, which stands beside it.
#[derive(Clone)]
pub(super) struct Item { left: u32, key: i64, raw: Bytes }
/// Some bytes of a buffer that others may share, usually the page they came from.
#[derive(Clone)]
pub(super) struct Bytes { buf: Rc<[u8]>, at: u32, len: u32 }
impl std::ops::Deref for Bytes { type Target = [u8]; #[inline] fn deref(&self) -> &[u8] { &self.buf[self.at as usize..(self.at + self.len) as usize] } }
impl From<Vec<u8>> for Bytes { fn from(v: Vec<u8>) -> Bytes { Bytes { at: 0, len: v.len() as u32, buf: v.into() } } }
#[derive(Clone)]
pub(super) struct Node { table: bool, leaf: bool, items: Vec<Item>, /** the last child */ right: u32 }

/// How much of a payload of `n` bytes stays in the cell.
fn local(n: u64, room: usize, table: bool) -> usize {
    let (n, u) = (n as usize, room);
    let max = if table { u - 35 } else { (u - 12) * 64 / 255 - 23 };
    if n <= max { return n }
    let min = (u - 12) * 32 / 255 - 23;
    let k = min + (n - min) % (u - 4);
    if k <= max { k } else { min }
}

impl Node {
    pub fn empty(table: bool, leaf: bool) -> Node { Node { table, leaf, items: vec![], right: 0 } }
    fn read(buf: Rc<[u8]>, page: u32, room: usize) -> Res<Node> {
        let b = &buf[..];
        let at = if page == 1 { 100 } else { 0 };
        let (table, leaf) = match b[at] { 2 => (false, false), 5 => (true, false), 10 => (false, true), 13 => (true, true), _ => return corrupt(format!("page {page} is not part of a b-tree")) };
        let b = &b[..room];
        let n = u16::from_be_bytes([b[at + 3], b[at + 4]]) as usize;
        let head = at + if leaf { 8 } else { 12 };
        if head + 2 * n > room { return corrupt(format!("page {page} has too many cells")) }
        let mut items = Vec::with_capacity(n);
        for i in 0..n {
            let p = u16::from_be_bytes([b[head + 2 * i], b[head + 2 * i + 1]]) as usize;
            if p < head + 2 * n || p + 4 > room { return corrupt(format!("page {page} has a cell outside its space")) }
            let (left, start) = if leaf { (0, p) } else { (be(b, p), p + 4) };
            let mut q = start;
            let (mut key, mut end) = (0, 0);
            if !table || leaf {
                let (len, k) = varint(&b[q..])?;
                q += k;
                if table { let (r, k) = varint(&b[q..])?; key = r as i64; q += k }
                if len > 0x7fff_ffff { return corrupt("a payload is too long") }
                let l = local(len, room, table);
                end = q + l + if (l as u64) < len { 4 } else { 0 };
            } else { let (r, k) = varint(&b[q..])?; key = r as i64; end = end.max(q + k) }
            if end > room || end < start { return corrupt(format!("page {page} has a cell that runs past its end")) }
            items.push(Item { left, key, raw: Bytes { buf: buf.clone(), at: start as u32, len: (end - start) as u32 } });
        }
        Ok(Node { table, leaf, items, right: if leaf { 0 } else { be(b, at + 8) } })
    }
    fn weigh(&self, i: &Item) -> usize { (i.raw.len() + if self.leaf { 0 } else { 4 }).max(4) + 2 }
    fn used(&self) -> usize { self.items.iter().map(|i| self.weigh(i)).sum() }
    /// Space for cells and their pointers.
    fn space(&self, page: u32, room: usize) -> usize { room - if self.leaf { 8 } else { 12 } - if page == 1 { 100 } else { 0 } }
    /// Lays the page out. `head` is the file's header, for page 1.
    pub fn write(&self, size: usize, room: usize, head: Option<&[u8; 100]>) -> Res<Vec<u8>> {
        let mut b = vec![0; size];
        let at = if let Some(h) = head { b[..100].copy_from_slice(h); 100 } else { 0 };
        b[at] = match (self.table, self.leaf) { (false, false) => 2, (true, false) => 5, (false, true) => 10, (true, true) => 13 };
        b[at + 3..at + 5].copy_from_slice(&(self.items.len() as u16).to_be_bytes());
        let mut slot = at + 8;
        if !self.leaf { put(&mut b, slot, self.right); slot += 4 }
        let mut end = room;
        if self.used() > room - slot { return corrupt("a page overflowed while it was written") }
        for i in &self.items {
            end -= self.weigh(i) - 2;
            let mut p = end;
            if !self.leaf { put(&mut b, p, i.left); p += 4 }
            b[p..p + i.raw.len()].copy_from_slice(&i.raw);
            b[slot..slot + 2].copy_from_slice(&(end as u16).to_be_bytes());
            slot += 2;
        }
        // 65536 does not fit and is written as 0
        b[at + 5..at + 7].copy_from_slice(&(end as u16).to_be_bytes());
        Ok(b)
    }
    fn child(&self, i: usize) -> u32 { self.items.get(i).map_or(self.right, |x| x.left) }
    fn set_child(&mut self, i: usize, p: u32) { match self.items.get_mut(i) { Some(x) => x.left = p, None => self.right = p } }
    pub fn children(&self) -> Vec<u32> { if self.leaf { vec![] } else { (0..=self.items.len()).map(|i| self.child(i)).collect() } }
    /// The payload's length, where it starts, and the first overflow page or 0.
    fn payload(&self, i: &Item) -> Res<(usize, usize, u32)> {
        let (n, mut q) = varint(&i.raw)?;
        if self.table { q += varint(&i.raw[q..])?.1 }
        // `read` and `cell` have made sure that `raw` is long enough
        let over = n as usize > i.raw.len() - q;
        Ok((n as usize, q, if over { be(&i.raw, i.raw.len() - 4) } else { 0 }))
    }
    pub fn chains(&self) -> Vec<u32> { if self.table && !self.leaf { vec![] } else { self.items.iter().filter_map(|i| self.payload(i).ok()).map(|p| p.2).filter(|p| *p > 0).collect() } }
}

impl File {
    /// Brings a b-tree page in.
    pub(super) fn node(&mut self, p: u32) -> Res<&Rc<Node>> {
        if !self.nodes.contains_key(&p) { let n = Node::read(self.raw(p)?.into(), p, self.room)?; self.nodes.insert(p, Rc::new(n)); }
        Ok(&self.nodes[&p])
    }
    /// The same, to change it.
    fn edit(&mut self, p: u32) -> Res<&mut Node> {
        if !self.in_write() { return Err(Error::Unsupported("writing outside a write transaction")) }
        self.node(p)?;
        self.touched.insert(p);
        Ok(Rc::make_mut(self.nodes.get_mut(&p).expect("just read")))
    }
    /// The whole payload of a cell.
    fn whole(&mut self, p: u32, i: usize) -> Res<Vec<u8>> { let n = self.node(p)?.clone(); self.payload_of(&n, i) }
    fn payload_of(&self, n: &Node, i: usize) -> Res<Vec<u8>> {
        let room = self.room;
        let (len, q, mut next) = n.payload(&n.items[i])?;
        let raw = &n.items[i].raw;
        if next == 0 { return Ok(raw[q..].to_vec()) }
        let mut out = raw[q..raw.len() - 4].to_vec();
        while out.len() < len {
            if next == 0 { return corrupt("an overflow chain is too short") }
            let b = self.raw(next)?;
            let k = (len - out.len()).min(room - 4);
            out.extend(&b[4..4 + k]);
            next = be(&b, 0);
        }
        Ok(out)
    }
    fn cell(&mut self, table: bool, key: i64, data: &[u8]) -> Res<Item> {
        if data.len() > 1_000_000_000 { return Err(Error::Unsupported("a row of more than 1 GB")) }
        let mut raw = vec![];
        put_varint(data.len() as u64, &mut raw);
        if table { put_varint(key as u64, &mut raw) }
        let l = local(data.len() as u64, self.room, table);
        raw.extend_from_slice(&data[..l]);
        if l < data.len() {
            let parts: Vec<&[u8]> = data[l..].chunks(self.room - 4).collect();
            let pages = parts.iter().map(|_| self.take_page()).collect::<Res<Vec<u32>>>()?;
            for (i, d) in parts.iter().enumerate() {
                let mut b = vec![0; self.size];
                put(&mut b, 0, pages.get(i + 1).copied().unwrap_or(0));
                b[4..4 + d.len()].copy_from_slice(d);
                self.plain.insert(pages[i], b);
            }
            raw.extend(pages[0].to_be_bytes());
        }
        Ok(Item { left: 0, key, raw: raw.into() })
    }
    fn free_chain(&mut self, first: u32) -> Res<()> {
        let mut p = first;
        while p > 0 { let next = be(&self.raw(p)?, 0); self.free_page(p)?; p = next }
        Ok(())
    }
    fn free_item(&mut self, p: u32, i: usize) -> Res<()> { let n = self.node(p)?; let c = n.payload(&n.items[i])?.2; self.free_chain(c) }

    // ---- reading ----

    /// Hands over the rows of a table in order, as row ids and records, until `f` says `false`.
    pub fn scan(&mut self, root: u32, f: &mut dyn FnMut(i64, &[u8]) -> Res<bool>) -> Res<()> { self.visit(root, true, f) }
    /// The same for the keys of an index.
    pub fn scan_index(&mut self, root: u32, f: &mut dyn FnMut(&[u8]) -> Res<bool>) -> Res<()> { self.visit(root, false, &mut |_, r| f(r)) }
    fn visit(&mut self, root: u32, table: bool, f: &mut dyn FnMut(i64, &[u8]) -> Res<bool>) -> Res<()> {
        if self.count == 0 { return Ok(()) }
        let mut stack = vec![(root, 0)];
        let (mut seen, mut last) = (0u64, None);
        while let Some((p, i)) = stack.pop() {
            let most = self.count as u64;
            let n = self.node(p)?;
            if n.table != table { return corrupt(format!("page {p} belongs to the other kind of tree")) }
            let (len, leaf) = (n.items.len(), n.leaf);
            if i == 0 { seen += 1; if seen > most { return corrupt("a tree contains itself") } }
            if leaf {
                for i in 0..len {
                    let key = self.node(p)?.items[i].key;
                    if table && last.replace(key).is_some_and(|l| l >= key) { return corrupt(format!("row ids out of order on page {p}")) }
                    let d = self.whole(p, i)?;
                    if !f(key, &d)? { return Ok(()) }
                }
                continue;
            }
            if !table && i > 0 { let d = self.whole(p, i - 1)?; if !f(0, &d)? { return Ok(()) } }
            if i < len { stack.push((p, i + 1)) }
            let c = self.node(p)?.child(i);
            stack.push((c, 0));
            if stack.len() > 64 { return corrupt("a tree is too deep") }
        }
        Ok(())
    }
    /// The way to the leaf for a row id: pages and places in them.
    fn descend(&mut self, root: u32, key: i64) -> Res<(Vec<(u32, usize)>, bool)> {
        let mut path = vec![];
        let mut p = root;
        loop {
            if path.len() > 40 { return corrupt("a tree is too deep") }
            let n = self.node(p)?;
            if !n.table { return corrupt(format!("page {p} belongs to an index")) }
            let i = n.items.partition_point(|x| x.key < key);
            path.push((p, i));
            if n.leaf { let hit = n.items.get(i).is_some_and(|x| x.key == key); return Ok((path, hit)) }
            p = n.child(i);
        }
    }
    /// The same for an index key. It may be found before the leaf.
    fn seek(&mut self, root: u32, key: &[Cell], parts: &[Part]) -> Res<(Vec<(u32, usize)>, bool)> {
        // a key given whole is equal only to itself
        let mut path = vec![];
        let mut p = root;
        loop {
            if path.len() > 40 { return corrupt("a tree is too deep") }
            let n = self.node(p)?;
            if n.table { return corrupt(format!("page {p} belongs to a table")) }
            let (mut a, mut b, mut hit) = (0, n.items.len(), false);
            while a < b {
                let m = (a + b) / 2;
                let n = self.node(p)?.clone();
                match self.compare_item(&n, m, key, parts)? { Ordering::Less => a = m + 1, Ordering::Equal => { hit = true; a = m; break } Ordering::Greater => b = m }
            }
            path.push((p, a));
            let n = self.node(p)?;
            if hit || n.leaf { return Ok((path, hit)) }
            p = n.child(a);
        }
    }
    fn compare_item(&self, n: &Node, i: usize, key: &[Cell], parts: &[Part]) -> Res<Ordering> {
        let (_, q, over) = n.payload(&n.items[i])?;
        if over == 0 { compare_start(&n.items[i].raw[q..], key, parts) } else { compare_start(&self.payload_of(n, i)?, key, parts) }
    }
    pub fn get(&mut self, root: u32, rowid: i64) -> Res<Option<Vec<u8>>> {
        let (path, hit) = self.descend(root, rowid)?;
        let (p, i) = path[path.len() - 1];
        if hit { self.whole(p, i).map(Some) } else { Ok(None) }
    }
    pub fn has(&mut self, root: u32, rowid: i64) -> Res<bool> { if self.count == 0 { return Ok(false) } Ok(self.descend(root, rowid)?.1) }
    /// How many rows or keys a tree has.
    pub fn count(&mut self, root: u32) -> Res<u64> {
        if self.count == 0 { return Ok(0) }
        let (mut stack, mut sum, mut seen) = (vec![root], 0, 0);
        while let Some(p) = stack.pop() {
            seen += 1;
            if seen > self.count { return corrupt("a tree contains itself") }
            let n = self.node(p)?;
            if n.leaf || !n.table { sum += n.items.len() as u64 }
            stack.extend(n.children());
        }
        Ok(sum)
    }
    /// The same, guessed from one way down.
    pub fn about(&mut self, root: u32) -> Res<u64> {
        if self.count == 0 { return Ok(0) }
        let (mut p, mut k) = (root, 1u64);
        for _ in 0..40 { let n = self.node(p)?; if n.leaf { return Ok(k.saturating_mul(n.items.len() as u64)) } k = k.saturating_mul(n.items.len() as u64 + 1); p = n.child(n.items.len() / 2) }
        corrupt("a tree is too deep")
    }
    pub fn last_rowid(&mut self, root: u32) -> Res<Option<i64>> {
        let mut p = root;
        for _ in 0..40 { let n = self.node(p)?; if n.leaf { return Ok(n.items.last().map(|i| i.key)) } p = n.right }
        corrupt("a tree is too deep")
    }

    // ---- writing ----

    pub(super) fn new_tree(&mut self, table: bool) -> Res<u32> {
        let p = self.take_page()?;
        self.nodes.insert(p, Rc::new(Node::empty(table, true)));
        self.touched.insert(p);
        Ok(p)
    }
    /// Frees a whole tree, or all of it but the root.
    pub(super) fn drop_tree(&mut self, root: u32) -> Res<()> { self.clear(root)?; self.free_page(root) }
    pub fn clear(&mut self, root: u32) -> Res<()> {
        let (mut pages, mut i) = (vec![root], 0);
        while i < pages.len() {
            let n = self.node(pages[i])?;
            let (kids, chains) = (n.children(), n.chains());
            pages.extend(kids);
            for c in chains { self.free_chain(c)? }
            if i > 0 { self.free_page(pages[i])? }
            if pages.len() > self.count as usize { return corrupt("a tree contains itself") }
            i += 1;
        }
        let n = self.edit(root)?;
        *n = Node::empty(n.table, true);
        Ok(())
    }
    /// Adds a row, or replaces the one with this id.
    pub fn insert(&mut self, root: u32, rowid: i64, record: &[u8]) -> Res<()> {
        let (path, hit) = self.descend(root, rowid)?;
        let (p, i) = path[path.len() - 1];
        self.edit(p)?;
        if hit { self.free_item(p, i)? }
        let c = self.cell(true, rowid, record)?;
        let n = self.edit(p)?;
        if hit { n.items[i] = c } else { n.items.insert(i, c) }
        self.settle(&path)
    }
    pub fn delete(&mut self, root: u32, rowid: i64) -> Res<bool> {
        let (path, hit) = self.descend(root, rowid)?;
        if !hit { return Ok(false) }
        let (p, i) = path[path.len() - 1];
        self.edit(p)?;
        self.free_item(p, i)?;
        self.edit(p)?.items.remove(i);
        self.settle(&path)?;
        Ok(true)
    }
    /// Adds a key, which ends in the row id, to an index. `false` if it is there already.
    pub fn insert_key(&mut self, root: u32, key: &[Cell], parts: &[Part]) -> Res<bool> {
        let (path, hit) = self.seek(root, key, parts)?;
        if hit { return Ok(false) }
        let (p, i) = path[path.len() - 1];
        self.edit(p)?;
        let old = self.old_records();
        let c = self.cell(false, 0, &super::encode(key, old))?;
        self.edit(p)?.items.insert(i, c);
        self.settle(&path)?;
        Ok(true)
    }
    pub fn delete_key(&mut self, root: u32, key: &[Cell], parts: &[Part]) -> Res<bool> {
        let (mut path, hit) = self.seek(root, key, parts)?;
        if !hit { return Ok(false) }
        let (p, i) = path[path.len() - 1];
        self.edit(p)?;
        self.free_item(p, i)?;
        if self.node(p)?.leaf { self.edit(p)?.items.remove(i); self.settle(&path)?; return Ok(true) }
        // the key before it, which is in a leaf, takes its place
        let mut q = self.node(p)?.child(i);
        loop {
            if path.len() > 40 { return corrupt("a tree is too deep") }
            let n = self.node(q)?;
            path.push((q, n.items.len()));
            if n.leaf { break }
            q = n.right;
        }
        let Some(mut x) = self.edit(q)?.items.pop() else { return corrupt(format!("page {q} is empty")) };
        x.left = self.node(p)?.items[i].left;
        self.edit(p)?.items[i] = x;
        self.settle(&path)?;
        Ok(true)
    }
    /// Makes every page on the way to the root neither too full nor too empty.
    fn settle(&mut self, path: &[(u32, usize)]) -> Res<()> {
        let room = self.room;
        for d in (0..path.len()).rev() {
            let p = path[d].0;
            let n = self.node(p)?;
            let (used, space) = (n.used(), n.space(p, room));
            if d > 0 {
                if used > space || used < space / 3 || n.items.is_empty() { self.spread(path[d - 1].0, path[d - 1].1)? }
                continue;
            }
            if used > space {
                // the root keeps its page, so what it holds moves one level down
                let n = self.node(p)?;
                let (table, leaf) = (n.table, n.leaf);
                let below = self.take_page()?;
                let n = std::mem::replace(self.edit(p)?, Node { table, leaf: false, items: vec![], right: below });
                debug_assert_eq!(n.leaf, leaf);
                self.nodes.insert(below, Rc::new(n));
                self.touched.insert(below);
                self.spread(p, 0)?;
            }
            // one child left: its contents move up, if they fit
            loop {
                let n = self.node(p)?;
                if n.leaf || !n.items.is_empty() { break }
                let c = n.right;
                let k = self.node(c)?;
                if k.used() > k.space(p, room) { break }
                let k = (**k).clone();
                *self.edit(p)? = k;
                self.free_page(c)?;
            }
        }
        Ok(())
    }
    /// Shares the cells of child `i` of `parent` and its neighbours evenly among as many pages as
    /// they need.
    fn spread(&mut self, parent: u32, i: usize) -> Res<()> {
        let kids = self.edit(parent)?.items.len();
        let a = i.saturating_sub(1).min(kids.saturating_sub(2));
        let b = (a + 2).min(kids);
        let mut pages: Vec<u32> = { let n = self.node(parent)?; (a..=b).map(|k| n.child(k)).collect() };
        let (table, leaf) = { let n = self.node(pages[0])?; (n.table, n.leaf) };
        // all cells in order; but a table's leaves have every row, so what separates them goes
        let between: Vec<Item> = self.edit(parent)?.items.drain(a..b).collect();
        let (mut all, mut ends): (Vec<Item>, Vec<u32>) = (vec![], vec![]);
        let drop_between = table && leaf;
        for (k, p) in pages.iter().enumerate() {
            let n = self.edit(*p)?;
            if n.table != table || n.leaf != leaf { return corrupt(format!("page {p} is at the wrong level")) }
            all.append(&mut n.items);
            ends.push(n.right);
            // a separator takes its left neighbour's last child down with it
            if let (Some(s), false) = (between.get(k), drop_between) { all.push(Item { left: ends[k], ..s.clone() }) }
        }
        let room = self.room;
        let shape = Node { table, leaf, items: vec![], right: 0 };
        let space = shape.space(2, room);
        let w: Vec<usize> = all.iter().map(|x| shape.weigh(x)).collect();
        let grows = i >= kids && all.len() > 1 && self.at_end(&w, space);
        let cuts = cut(&w, space, !drop_between, grows);
        while pages.len() < cuts.len() { let p = self.take_page()?; self.nodes.insert(p, Rc::new(Node::empty(table, leaf))); self.touched.insert(p); pages.push(p) }
        let mut from = all.into_iter();
        let (mut at, mut seps) = (0, vec![]);
        let count = cuts.len();
        for (k, end) in cuts.into_iter().enumerate() {
            let items: Vec<Item> = from.by_ref().take(end - at).collect();
            at = end;
            let p = pages[k];
            let mut right = ends[ends.len() - 1];
            if k + 1 < count {
                if drop_between {
                    let key = items[items.len() - 1].key;
                    let mut raw = vec![];
                    put_varint(key as u64, &mut raw);
                    seps.push(Item { left: p, key, raw: raw.into() });
                } else {
                    let s = from.next().expect("a cell to separate pages");
                    at += 1;
                    right = s.left;
                    seps.push(Item { left: p, ..s });
                }
            }
            let n = self.edit(p)?;
            n.items = items;
            n.right = if leaf { 0 } else { right };
        }
        for p in pages.drain(count..).collect::<Vec<_>>() { self.free_page(p)? }
        let n = self.edit(parent)?;
        n.set_child(a, pages[count - 1]);
        n.items.splice(a..a, seps);
        Ok(())
    }
    /// Is this an overflow by adding at the end, where full pages can stay full?
    fn at_end(&self, w: &[usize], space: usize) -> bool { w.iter().sum::<usize>() > space * 2 }
}

/// A place in a tree. It keeps the nodes it is in as they were, so it is good for as long as
/// nothing is written to the tree.
pub struct Cursor { at: Vec<(Rc<Node>, usize)> }
impl Cursor {
    pub fn new() -> Cursor { Cursor { at: vec![] } }
    pub fn valid(&self) -> bool { !self.at.is_empty() }
    fn push(&mut self, f: &mut File, p: u32, i: usize) -> Res<()> { if self.at.len() > 40 { return corrupt("a tree is too deep") } self.at.push((f.node(p)?.clone(), i)); Ok(()) }
    fn left(&mut self, f: &mut File, mut p: u32) -> Res<()> { loop { self.push(f, p, 0)?; let n = &self.at[self.at.len() - 1].0; if n.leaf { return self.settle(f) } p = n.child(0) } }
    fn right(&mut self, f: &mut File, mut p: u32) -> Res<()> {
        loop {
            self.push(f, p, 0)?;
            let l = self.at.len() - 1;
            let n = self.at[l].0.clone();
            self.at[l].1 = n.items.len();
            if n.leaf { return self.prev_up() }
            p = n.right;
        }
    }
    /// After the end of a leaf: on to the next item, which may be further up.
    fn settle(&mut self, f: &mut File) -> Res<()> {
        while let Some((n, i)) = self.at.last() {
            if *i < n.items.len() {
                if n.leaf || !n.table { return Ok(()) }
                // a table's rows are all in the leaves
                let (l, c) = (self.at.len() - 1, n.child(i + 1));
                self.at[l].1 += 1;
                return self.left(f, c);
            }
            self.at.pop();
        }
        Ok(())
    }
    fn prev_up(&mut self) -> Res<()> {
        while let Some((n, i)) = self.at.last_mut() { if *i > 0 { *i -= 1; debug_assert!(n.leaf || !n.table || n.items.len() > *i); return Ok(()) } self.at.pop(); }
        Ok(())
    }
    pub fn first(&mut self, f: &mut File, root: u32) -> Res<()> { self.at.clear(); if f.count == 0 { return Ok(()) } self.left(f, root) }
    pub fn last(&mut self, f: &mut File, root: u32) -> Res<()> { self.at.clear(); if f.count == 0 { return Ok(()) } self.right(f, root) }
    pub fn next(&mut self, f: &mut File) -> Res<()> {
        let Some((n, i)) = self.at.last_mut() else { return Ok(()) };
        *i += 1;
        if n.leaf { if *i < n.items.len() { return Ok(()) } return self.settle(f) }
        let c = n.child(*i);
        self.left(f, c)
    }
    pub fn prev(&mut self, f: &mut File) -> Res<()> {
        let Some((n, i)) = self.at.last_mut() else { return Ok(()) };
        if n.leaf {
            if *i > 0 { *i -= 1; return Ok(()) }
            loop {
                self.at.pop();
                let Some((n, i)) = self.at.last_mut() else { return Ok(()) };
                if *i == 0 { continue }
                *i -= 1;
                // for a table, the child before; for an index, the key between
                if n.table { let c = n.child(*i); return self.right(f, c) }
                return Ok(());
            }
        }
        let c = n.child(*i);
        self.right(f, c)
    }
    /// Goes to the first row with this id or a higher one.
    pub fn seek_row(&mut self, f: &mut File, root: u32, id: i64) -> Res<()> {
        self.at.clear();
        if f.count == 0 { return Ok(()) }
        let mut p = root;
        loop {
            self.push(f, p, 0)?;
            let l = self.at.len() - 1;
            let n = self.at[l].0.clone();
            if !n.table { return corrupt(format!("page {p} belongs to an index")) }
            let i = n.items.partition_point(|x| x.key < id);
            self.at[l].1 = i;
            if n.leaf { return self.settle(f) }
            p = n.child(i);
        }
    }
    /// Goes to the first key that starts with `key` or comes after it; `past` skips those that start with it.
    pub fn seek_key(&mut self, f: &mut File, root: u32, key: &[Cell], parts: &[Part], past: bool) -> Res<()> {
        self.at.clear();
        if f.count == 0 { return Ok(()) }
        let mut p = root;
        loop {
            self.push(f, p, 0)?;
            let l = self.at.len() - 1;
            let n = self.at[l].0.clone();
            if n.table { return corrupt(format!("page {p} belongs to a table")) }
            let (mut a, mut b) = (0, n.items.len());
            while a < b { let m = (a + b) / 2; let o = f.compare_item(&n, m, key, parts)?; if o.is_lt() || (past && o.is_eq()) { a = m + 1 } else { b = m } }
            self.at[l].1 = a;
            if n.leaf { return self.settle(f) }
            p = n.child(a);
        }
    }
    pub fn rowid(&self) -> i64 { self.at.last().map_or(0, |(n, i)| n.items[*i].key) }
    /// Looks at the record or key here.
    #[inline]
    pub fn with<T>(&self, f: &File, g: impl FnOnce(&[u8]) -> Res<T>) -> Res<T> {
        let Some((n, i)) = self.at.last() else { return corrupt("a cursor is nowhere") };
        let (_, q, over) = n.payload(&n.items[*i])?;
        if over == 0 { g(&n.items[*i].raw[q..]) } else { g(&f.payload_of(n, *i)?) }
    }
}
impl Default for Cursor { fn default() -> Self { Self::new() } }

/// Where to cut cells of these sizes into pages: the end of each page. If `sep`, the cell after
/// each cut goes up to the parent. If `grows`, pages are filled; otherwise they get equal shares.
fn cut(w: &[usize], space: usize, sep: bool, grows: bool) -> Vec<usize> {
    let pack = |target: usize| {
        let (mut ends, mut sum, mut i) = (vec![], 0, 0);
        let mut start = 0;
        while i < w.len() {
            if i > start && sum + w[i] > target { ends.push(i); if sep { i += 1 } start = i; sum = 0; continue }
            sum += w[i];
            i += 1;
        }
        // nothing left after a separator: it stays a cell, and the one before it goes up
        if sep && start >= w.len() && !ends.is_empty() { *ends.last_mut().expect("not empty") -= 1 }
        ends.push(w.len());
        ends
    };
    let full = pack(space);
    if grows || full.len() == 1 { return full }
    // the smallest even share that needs no more pages
    let (mut a, mut b) = ((w.iter().sum::<usize>() / full.len()).min(space), space);
    while a < b { let m = (a + b) / 2; if pack(m).len() <= full.len() { b = m } else { a = m + 1 } }
    let even = pack(a);
    // huge cells can leave a page with nothing but separators around it
    if std::iter::once(&0).chain(&even).zip(&even).enumerate().any(|(k, (x, y))| *y < *x + 1 + (sep && k > 0) as usize) { full } else { even }
}
