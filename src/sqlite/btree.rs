//! SQLite's b-trees. Tables keep their rows in the leaves, by row id. Indexes keep keys, each
//! ending in a row id, in all nodes.
//!
//! A node in use has its cells in one buffer, in the order they came, and a list of where they
//! are; it is laid out as a page again on commit. Beside them is a number for each cell that
//! sorts like its key, so that most searches look at no cell at all.
use super::pager::{be, put, File};
use super::record::{compare_start, encode_into, mark, marks, record_mark, put_varint, same_room, varint, Cell, Part};
use super::{corrupt, Error, Res};
use std::cell::{Cell as Flag, OnceCell};
use std::rc::Rc;

#[derive(Clone)]
pub struct Node { table: bool, leaf: bool, /** the last child */ right: u32, room: u32, /** the cells, and what is left of old ones */ data: Vec<u8>, at: Vec<u32>, /** what the cells take on a page; `UNKNOWN` until it matters */ live: u32, keys: OnceCell<Vec<u64>>, /** searches so far, up to the one that makes `keys` */ asked: Flag<u8> }
const UNKNOWN: u32 = u32::MAX;
/// Where the parts of a cell are. `key` is the row id, `start` is past the left child.
struct Raw { key: i64, start: usize, body: usize, len: usize, end: usize }
impl Raw { fn spills(&self) -> bool { self.len > self.end - self.body } }

/// How much of a payload of `n` bytes stays in the cell.
fn local(n: u64, room: usize, table: bool) -> usize {
    let (n, u) = (n as usize, room);
    let max = if table { u - 35 } else { (u - 12) * 64 / 255 - 23 };
    if n <= max { return n }
    let min = (u - 12) * 32 / 255 - 23;
    let k = min + (n - min) % (u - 4);
    if k <= max { k } else { min }
}
#[inline]
fn order(rowid: i64) -> u64 { rowid as u64 ^ 1 << 63 }

impl Node {
    pub fn empty(table: bool, leaf: bool, room: usize) -> Node { Node { table, leaf, right: 0, room: room as u32, data: Vec::new(), at: Vec::new(), live: 0, keys: if table { OnceCell::from(Vec::new()) } else { OnceCell::new() }, asked: Flag::new(0) } }
    pub fn read(data: Vec<u8>, page: u32, room: usize) -> Res<Node> {
        let b = &data[..];
        let at = if page == 1 { 100 } else { 0 };
        let (table, leaf) = match b[at] { 2 => (false, false), 5 => (true, false), 10 => (false, true), 13 => (true, true), _ => return corrupt(format!("page {page} is not part of a b-tree")) };
        let n = u16::from_be_bytes([b[at + 3], b[at + 4]]) as usize;
        let head = at + if leaf { 8 } else { 12 };
        if head + 2 * n > room { return corrupt(format!("page {page} has too many cells")) }
        let list: Vec<u32> = b[head..head + 2 * n].chunks_exact(2).map(|c| u16::from_be_bytes([c[0], c[1]]) as u32).collect();
        if list.iter().any(|p| (*p as usize) < head + 2 * n || *p as usize + 4 > room) { return corrupt(format!("page {page} has a cell outside its space")) }
        let right = if leaf { 0 } else { be(b, at + 8) };
        let mut data = data;
        data.truncate(room);
        Ok(Node { table, leaf, right, room: room as u32, data, at: list, live: UNKNOWN, keys: OnceCell::new(), asked: Flag::new(0) })
    }
    pub fn len(&self) -> usize { self.at.len() }
    pub fn is_leaf(&self) -> bool { self.leaf }
    #[inline(always)]
    fn raw(&self, i: usize) -> Res<Raw> {
        let start = self.at[i] as usize + if self.leaf { 0 } else { 4 };
        let d = &self.data[..];
        let mut q = start;
        if self.table && !self.leaf { let (r, k) = varint(&d[q..])?; return Ok(Raw { key: r as i64, start, body: q + k, len: 0, end: q + k }) }
        let (len, k) = match d.get(q) { Some(c) if *c < 128 => (*c as u64, 1), _ => varint(&d[q.min(d.len())..])? };
        q += k;
        let mut key = 0;
        if self.table {
            // most row ids take one to three bytes
            let (r, k) = match d.get(q..q + 3) { Some(&[a, ..]) if a < 128 => (a as u64, 1), Some(&[a, b, _]) if b < 128 => ((a as u64 & 127) << 7 | b as u64, 2), Some(&[a, b, c]) if c < 128 => ((a as u64 & 127) << 14 | (b as u64 & 127) << 7 | c as u64, 3), _ => varint(&d[q..])? };
            key = r as i64;
            q += k;
        }
        if len > 0x7fff_ffff { return corrupt("a payload is too long") }
        let mut end = q + len as usize;
        if end - q > self.room as usize / 6 { let l = local(len, self.room as usize, self.table); end = q + l + if (l as u64) < len { 4 } else { 0 } }
        if end > d.len() { return corrupt("a cell runs past its page") }
        Ok(Raw { key, start, body: q, len: len as usize, end })
    }
    fn weigh(&self, r: &Raw) -> u32 { ((r.end - r.start).max(if self.leaf { 4 } else { 0 }) + if self.leaf { 2 } else { 6 }) as u32 }
    fn measure(&self) -> Res<u32> { if self.live != UNKNOWN { return Ok(self.live) } let mut n = 0; for i in 0..self.len() { n += self.weigh(&self.raw(i)?) } Ok(n) }
    /// Space for cells and their pointers.
    fn space(&self, page: u32) -> u32 { self.room - if self.leaf { 8 } else { 12 } - if page == 1 { 100 } else { 0 } }
    /// Lays the page out. `head` is the file's header, for page 1.
    pub fn write(&self, size: usize, head: Option<&[u8; 100]>) -> Res<Vec<u8>> {
        let mut b = vec![0; size];
        let at = if let Some(h) = head { b[..100].copy_from_slice(h); 100 } else { 0 };
        b[at] = match (self.table, self.leaf) { (false, false) => 2, (true, false) => 5, (false, true) => 10, (true, true) => 13 };
        b[at + 3..at + 5].copy_from_slice(&(self.len() as u16).to_be_bytes());
        let mut slot = at + 8;
        if !self.leaf { put(&mut b, slot, self.right); slot += 4 }
        let mut end = self.room as usize;
        if self.measure()? > self.space(if at > 0 { 1 } else { 2 }) { return corrupt("a page overflowed while it was written") }
        for i in 0..self.len() {
            let (p, r) = (self.at[i] as usize, self.raw(i)?);
            end -= (r.end - p).max(4);
            b[end..end + r.end - p].copy_from_slice(&self.data[p..r.end]);
            b[slot..slot + 2].copy_from_slice(&(end as u16).to_be_bytes());
            slot += 2;
        }
        // 65536 does not fit and is written as 0
        b[at + 5..at + 7].copy_from_slice(&(end as u16).to_be_bytes());
        Ok(b)
    }
    fn left(&self, i: usize) -> u32 { be(&self.data, self.at[i] as usize) }
    fn child(&self, i: usize) -> u32 { if i < self.at.len() { self.left(i) } else { self.right } }
    fn set_child(&mut self, i: usize, p: u32) { if i < self.at.len() { let at = self.at[i] as usize; put(&mut self.data, at, p) } else { self.right = p } }
    pub fn children(&self) -> Vec<u32> { if self.leaf { vec![] } else { (0..=self.len()).map(|i| self.child(i)).collect() } }
    /// The first pages of the payloads that go on elsewhere.
    pub fn chains(&self) -> Vec<u32> { if self.table && !self.leaf { return vec![] } (0..self.len()).filter_map(|i| self.chain(i).ok()).filter(|p| *p > 0).collect() }
    fn chain(&self, i: usize) -> Res<u32> { let r = self.raw(i)?; Ok(if r.spills() && !(self.table && !self.leaf) { be(&self.data, r.end - 4) } else { 0 }) }
    /// The row ids, or a number for each key that sorts like it: smaller ones are for smaller keys,
    /// while equal ones say nothing.
    fn keys(&self, parts: &[Part]) -> Res<&[u64]> {
        if let Some(k) = self.keys.get() { return Ok(k) }
        let mut v = Vec::with_capacity(self.len() + 8);
        for i in 0..self.len() { let r = self.raw(i)?; v.push(if self.table { order(r.key) } else { record_mark(&self.data[r.body..r.end - if r.spills() { 4 } else { 0 }], r.spills(), parts)? }) }
        Ok(self.keys.get_or_init(|| v))
    }
    /// The place of the first row with this id or a higher one.
    #[inline]
    fn row(&self, id: i64) -> Res<(usize, bool)> {
        if self.keys.get().is_none() && self.asked.replace(1) == 0 {
            let (mut a, mut b) = (0, self.len());
            while a < b { let m = (a + b) / 2; if self.raw(m)?.key < id { a = m + 1 } else { b = m } }
            return Ok((a, a < self.len() && self.raw(a)?.key == id));
        }
        let (k, id) = (self.keys(&[])?, order(id));
        // mostly there is no gap between them
        let i = match (k.first(), k.last()) { (Some(a), Some(b)) if *a <= id && id <= *b && b - a == k.len() as u64 - 1 => (id - a) as usize, (_, Some(b)) if *b < id => k.len(), _ => k.partition_point(|x| *x < id) };
        Ok((i, k.get(i) == Some(&id)))
    }
    fn tidy(&mut self) {
        let waste = self.data.len() + 2 * self.at.len() - (self.live as usize).min(self.data.len());
        if waste < self.room as usize { return }
        let mut d = Vec::with_capacity(self.room as usize * 2);
        for i in 0..self.at.len() { if let Ok(r) = self.raw(i) { let p = self.at[i] as usize; self.at[i] = d.len() as u32; d.extend_from_slice(&self.data[p..r.end]) } }
        self.data = d;
    }
    /// Puts a cell in place `i`, its bytes in pieces.
    #[inline]
    fn add(&mut self, i: usize, left: u32, key: u64, a: &[u8], b: &[u8]) {
        let n = a.len() + b.len() + if self.leaf { 0 } else { 4 };
        if self.data.len() + n > self.data.capacity() { self.tidy(); if self.data.capacity() == 0 { self.data.reserve(self.room as usize + 64) } }
        let p = self.data.len() as u32;
        if !self.leaf { self.data.extend_from_slice(&left.to_be_bytes()) }
        self.data.extend_from_slice(a);
        self.data.extend_from_slice(b);
        if i == self.at.len() { self.at.push(p) } else { self.at.insert(i, p) }
        if let Some(k) = self.keys.get_mut() { if i == k.len() { k.push(key) } else { k.insert(i, key) } }
        self.live += n.max(4) as u32 + 2;
    }
    fn remove(&mut self, i: usize) -> Res<()> {
        let w = self.weigh(&self.raw(i)?);
        self.at.remove(i);
        if let Some(k) = self.keys.get_mut() { k.remove(i); }
        self.live -= w;
        Ok(())
    }
    /// Puts another cell in place of one of a leaf.
    fn put(&mut self, i: usize, key: u64, a: &[u8], b: &[u8]) -> Res<()> {
        let (r, n) = (self.raw(i)?, a.len() + b.len());
        let mut p = r.start;
        if r.end - p != n {
            self.live = self.live + n.max(4) as u32 + 2 - self.weigh(&r);
            if self.data.len() + n > self.data.capacity() { self.tidy() }
            p = self.data.len();
            self.data.resize(p + n, 0);
            self.at[i] = p as u32;
        }
        self.data[p..p + a.len()].copy_from_slice(a);
        self.data[p + a.len()..p + n].copy_from_slice(b);
        if let Some(k) = self.keys.get_mut() { k[i] = key }
        Ok(())
    }
    /// A cell of another node goes to the end of this one.
    fn take(&mut self, n: &Node, i: usize, left: u32) -> Res<()> {
        let r = n.raw(i)?;
        let k = n.keys.get().map(|k| k[i]);
        if k.is_none() && self.keys.get().is_some() && !n.table { self.keys.take(); }
        self.add(self.len(), left, k.unwrap_or(if n.table { order(r.key) } else { 0 }), &n.data[r.start..r.end], &[]);
        Ok(())
    }
}

impl Node {
    /// The row id and record of a row in a leaf of a table, if all of it is here.
    #[inline(always)]
    pub fn cell(&self, i: usize) -> Res<Option<(i64, &[u8])>> { let r = self.raw(i)?; Ok(if r.spills() || !self.leaf || !self.table { None } else { Some((r.key, &self.data[r.body..r.end])) }) }
    /// The record or key in a place, if all of it is here.
    #[inline(always)]
    pub fn here(&self, i: usize) -> Res<Option<&[u8]>> { let r = self.raw(i)?; Ok(if r.spills() { None } else { Some(&self.data[r.body..r.end]) }) }
    /// The place after the last row with an id up to this one.
    pub fn upto(&self, id: i64) -> Res<usize> { self.row(id).map(|(i, hit)| i + hit as usize) }
    /// Takes the columns `want`, which are in order, and the row ids out of the rows in these places,
    /// if they are all whole numbers.
    #[inline]
    pub fn pull(&self, rows: impl Iterator<Item = usize>, want: &[usize], out: &mut [Vec<i64>], mut ids: Option<&mut Vec<i64>>) -> Res<bool> {
        const SIZES: [u8; 10] = [0, 1, 2, 3, 4, 6, 8, 8, 0, 0];
        for i in rows {
            let r = self.raw(i)?;
            if r.spills() { return Ok(false) }
            if let Some(v) = &mut ids { v.push(r.key) }
            let b = &self.data[r.body..r.end];
            let Some(&head) = b.first() else { return Ok(false) };
            if head > 127 || head as usize > b.len() { return Ok(false) }
            let (head, mut at, mut p, mut c) = (head as usize, head as usize, 1, 0);
            for (w, o) in want.iter().zip(&mut *out) {
                while c < *w {
                    if p >= head { return Ok(false) }
                    let t = b[p];
                    if t < 10 { at += SIZES[t as usize] as usize; p += 1 } else { let (t, k) = varint(&b[p..])?; if t > 0xffff_ffff { return Ok(false) } at += t.saturating_sub(12) as usize / 2; p += k }
                    c += 1;
                }
                if p >= head { return Ok(false) }
                let t = b[p];
                if t == 0 || t == 7 || t > 9 { return Ok(false) }
                let n = SIZES[t as usize] as usize;
                let end = at + n;
                if end > b.len() { return corrupt("a value runs past its record") }
                o.push(if t > 7 { t as i64 - 8 } else {
                    // the bytes before it come along, and are shifted out
                    let e = r.body + end;
                    if e >= 8 { let mut x = [0; 8]; x.copy_from_slice(&self.data[e - 8..e]); let out = 64 - 8 * n; i64::from_be_bytes(x) << out >> out } else { b[at..end].iter().skip(1).fold(b[at] as i8 as i64, |v, c| v << 8 | *c as i64) }
                });
                at = end;
                p += 1;
                c += 1;
            }
        }
        Ok(true)
    }
    /// Is no part of any row elsewhere?
    pub fn in_one_piece(&self) -> Res<bool> { for i in 0..self.len() { if self.raw(i)?.spills() { return Ok(false) } } Ok(true) }
    pub fn id(&self, i: usize) -> Res<i64> { self.raw(i).map(|r| r.key) }
    /// A copy of this leaf to change.
    pub fn draft(&self) -> Res<Node> { let mut n = Node { table: self.table, leaf: self.leaf, right: self.right, room: self.room, data: Vec::with_capacity(self.data.len().max(self.room as usize * 2)), at: self.at.clone(), live: self.measure()?, keys: self.keys.clone(), asked: Flag::new(1) }; n.data.extend_from_slice(&self.data); Ok(n) }
    /// Overwrites part of the record of a row, which begins at `from` in it.
    #[inline]
    pub fn poke(&mut self, i: usize, from: usize, b: &[u8]) -> Res<()> { let r = self.raw(i)?; self.data[r.body + from..r.body + from + b.len()].copy_from_slice(b); Ok(()) }
    /// Writes whole numbers over those in a column, for the rows `which`, where they take the same room.
    /// The others are left for `rest`, as are all rows with something else there.
    pub fn put_ints(&mut self, col: usize, from: usize, which: &[u32], new: &[i64], old: bool, rest: &mut Vec<u32>) -> Res<()> {
        for k in which {
            let r = self.raw(from + *k as usize)?;
            let b = &self.data[r.body..r.end];
            let at = if r.spills() { None } else { super::record::find_column(b, col)? };
            let v = new[*k as usize];
            match at.and_then(|(t, at)| same_room(&Cell::Int(v), t, old).map(|x| (at, x))) {
                // what comes after it stays as it is
                Some((at, (b, n))) => { let p = r.body + at; self.data[p..p + n].copy_from_slice(&b[..n]) }
                None => rest.push(*k),
            }
        }
        Ok(())
    }
    /// Another record for a row.
    pub fn swap(&mut self, i: usize, rec: &[u8]) -> Res<()> {
        let r = self.raw(i)?;
        self.live -= self.weigh(&r);
        let mut head = [0u8; 18];
        let k = put_varint(rec.len() as u64, &mut head);
        let k = k + put_varint(r.key as u64, &mut head[k..]);
        self.at[i] = self.data.len() as u32;
        self.data.extend_from_slice(&head[..k]);
        self.data.extend_from_slice(rec);
        self.live += (k + rec.len()).max(4) as u32 + 2;
        Ok(())
    }
    /// Takes out the rows in these places, which are in order.
    pub fn without(&mut self, gone: &[usize]) -> Res<()> {
        for i in gone { self.live -= self.weigh(&self.raw(*i)?) }
        fn cut<T: Copy>(v: &mut Vec<T>, gone: &[usize]) { let Some(&first) = gone.first() else { return }; let (mut to, mut g) = (first, gone.iter().peekable()); for i in first..v.len() { if g.peek() == Some(&&i) { g.next(); } else { v[to] = v[i]; to += 1 } } v.truncate(to) }
        cut(&mut self.at, gone);
        if let Some(k) = self.keys.get_mut() { cut(k, gone) }
        Ok(())
    }
    /// Is a record this long too long to stay in one piece?
    pub fn too_long(&self, n: usize) -> bool { n > self.room as usize - 35 }
}

/// Asks for the places that a binary search looks at first, all at once.
#[inline(always)]
fn warm(k: &[u64]) {
    if k.len() > 32 { for i in 1..8 { touch(&k[k.len() * i / 8]) } }
}

/// Asks for one place.
#[inline(always)]
fn touch<T>(p: *const T) {
    #[cfg(target_arch = "x86_64")]
    // SAFETY: a prefetch reads nothing and cannot fault; SSE is part of x86-64
    unsafe { std::arch::x86_64::_mm_prefetch(p.cast(), std::arch::x86_64::_MM_HINT_T0) }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = p;
}

impl File {
    /// Puts another leaf in place of the one with this row, with other contents for the same rows.
    pub fn put_leaf(&mut self, root: u32, id: i64, n: Node) -> Res<()> {
        let (path, _) = self.descend(root, id)?;
        let p = path.last().0;
        let fits = n.live <= n.space(p) && (n.live >= n.space(p) / 3 && n.len() > 0 || path.len == 1);
        self.set_node(p, n);
        if fits { Ok(()) } else { self.settle(&path) }
    }
    /// A key's cell after its length: what fits of the payload, and the page where it goes on.
    fn spill(&mut self, table: bool, data: &[u8]) -> Res<(usize, [u8; 4])> {
        if data.len() > 1_000_000_000 { return Err(Error::Unsupported("a row of more than 1 GB")) }
        let l = local(data.len() as u64, self.room, table);
        let parts: Vec<&[u8]> = data[l..].chunks(self.room - 4).collect();
        let pages = parts.iter().map(|_| self.take_page()).collect::<Res<Vec<u32>>>()?;
        for (i, d) in parts.iter().enumerate() {
            let mut b = vec![0; self.size];
            put(&mut b, 0, pages.get(i + 1).copied().unwrap_or(0));
            b[4..4 + d.len()].copy_from_slice(d);
            self.set_plain(pages[i], b);
        }
        Ok((l, pages[0].to_be_bytes()))
    }
    fn free_chain(&mut self, first: u32) -> Res<()> {
        let mut p = first;
        while p > 0 { let next = be(&self.raw(p)?, 0); self.free_page(p)?; p = next }
        Ok(())
    }
    fn payload_of(&self, n: &Node, i: usize) -> Res<Vec<u8>> {
        let r = n.raw(i)?;
        if !r.spills() { return Ok(n.data[r.body..r.end].to_vec()) }
        let mut out = n.data[r.body..r.end - 4].to_vec();
        let mut next = be(&n.data, r.end - 4);
        while out.len() < r.len {
            if next == 0 { return corrupt("an overflow chain is too short") }
            let b = self.raw(next)?;
            let k = (r.len - out.len()).min(self.room - 4);
            out.extend_from_slice(&b[4..4 + k]);
            next = be(&b, 0);
        }
        Ok(out)
    }
    /// Shows the record or key of a cell to `f`.
    #[inline]
    fn show<T>(&self, n: &Node, i: usize, f: impl FnOnce(&[u8]) -> Res<T>) -> Res<T> { let r = n.raw(i)?; if r.spills() { f(&self.payload_of(n, i)?) } else { f(&n.data[r.body..r.end]) } }

    // ---- reading ----

    /// Hands over the rows of a table in order, as row ids and records, until `f` says `false`.
    pub fn scan(&mut self, root: u32, f: &mut dyn FnMut(i64, &[u8]) -> Res<bool>) -> Res<()> { self.visit(root, true, f) }
    /// The same for the keys of an index.
    pub fn scan_index(&mut self, root: u32, f: &mut dyn FnMut(&[u8]) -> Res<bool>) -> Res<()> { self.visit(root, false, &mut |_, r| f(r)) }
    fn visit(&mut self, root: u32, table: bool, f: &mut dyn FnMut(i64, &[u8]) -> Res<bool>) -> Res<()> {
        if self.count == 0 { return Ok(()) }
        let mut stack: Vec<(Rc<Node>, usize)> = vec![(self.node(root)?.clone(), 0)];
        let (mut seen, mut last) = (0u64, None);
        while let Some((n, i)) = stack.pop() {
            if n.table != table { return corrupt("a page belongs to the other kind of tree") }
            if i == 0 { seen += 1; if seen > self.count as u64 { return corrupt("a tree contains itself") } }
            if n.leaf {
                for i in 0..n.len() {
                    let key = if table { n.raw(i)?.key } else { 0 };
                    if table && last.replace(key).is_some_and(|l| l >= key) { return corrupt("row ids out of order") }
                    if !self.show(&n, i, |d| f(key, d))? { return Ok(()) }
                }
                continue;
            }
            if !table && i > 0 && !self.show(&n, i - 1, |d| f(0, d))? { return Ok(()) }
            let c = n.child(i);
            if i < n.len() { stack.push((n, i + 1)) }
            stack.push((self.node(c)?.clone(), 0));
            if stack.len() > 64 { return corrupt("a tree is too deep") }
        }
        Ok(())
    }
    /// The way to the leaf for a row id: pages and places in them.
    fn descend(&mut self, root: u32, key: i64) -> Res<(Path, bool)> {
        let mut path = Path::new();
        let mut p = root;
        loop {
            let n = self.node(p)?;
            if !n.table { return corrupt(format!("page {p} belongs to an index")) }
            let (i, hit) = n.row(key)?;
            path.push(p, i)?;
            if n.leaf { return Ok((path, hit)) }
            p = n.child(i);
        }
    }
    /// The first place in a node whose key is not before `key`, or if `past` is after it; and whether it is equal.
    #[inline]
    fn place(&self, n: &Node, key: &[Cell], parts: &[Part], past: bool) -> Res<(usize, bool)> {
        let (mut a, mut b, mut hit) = (0, n.len(), false);
        if !key.is_empty() && (n.keys.get().is_some() || n.asked.replace(n.asked.get().saturating_add(1)) > 1) {
            let (k, (h, top, sure)) = (n.keys(parts)?, marks(key, parts));
            warm(k);
            a = k.partition_point(|x| *x < h);
            if k.get(a).is_none_or(|x| *x > top) { return Ok((a, false)) }
            if sure && !past { return Ok((a, true)) }
            b = a + if k.get(a + 1).is_none_or(|x| *x > top) { 1 } else { k[a..].partition_point(|x| *x <= top) };
            if sure { return Ok((b, true)) }
        }
        while a < b {
            let m = (a + b) / 2;
            let o = self.show(n, m, |d| compare_start(d, key, parts))?;
            hit |= o.is_eq();
            if o.is_lt() || (past && o.is_eq()) { a = m + 1 } else { b = m }
        }
        Ok((a, hit))
    }
    /// The way to an index key. It may be found before the leaf.
    fn seek(&mut self, root: u32, key: &[Cell], parts: &[Part]) -> Res<(Path, bool)> { self.seek_on(Path::new(), root, key, parts) }
    /// The rest of the way from page `p`.
    fn seek_on(&mut self, mut path: Path, mut p: u32, key: &[Cell], parts: &[Part]) -> Res<(Path, bool)> {
        loop {
            let n = self.node(p)?.clone();
            if n.table { return corrupt(format!("page {p} belongs to a table")) }
            let (i, hit) = self.place(&n, key, parts, false)?;
            path.push(p, i)?;
            if hit || n.leaf { return Ok((path, hit)) }
            p = n.child(i);
        }
    }
    /// The leaves and places of rows, looked up together so that waiting for memory overlaps.
    pub fn look_up_all(&mut self, root: u32, ids: &[i64], out: &mut Vec<Option<(Rc<Node>, usize)>>) -> Res<()> {
        out.clear();
        for id in ids {
            let mut p = root;
            let mut n = self.node(p)?;
            for _ in 0..40 {
                if !n.table { return corrupt(format!("page {p} belongs to an index")) }
                if n.leaf { break }
                p = n.child(n.row(*id)?.0);
                n = self.node(p)?;
            }
            out.push(Some((n.clone(), 0)));
        }
        for (o, id) in out.iter_mut().zip(ids) { if let Some((n, i)) = o { let (k, hit) = n.row(*id)?; if hit { *i = k } else { *o = None } } }
        let mut warm = 0u8;
        for (n, i) in out.iter().flatten() { warm ^= n.data[n.at[*i] as usize] }
        std::hint::black_box(warm);
        Ok(())
    }
    /// Shows the record of a cell to `f`.
    #[inline]
    pub fn see<T>(&self, n: &Node, i: usize, f: impl FnOnce(&[u8]) -> Res<T>) -> Res<T> { self.show(n, i, f) }
    /// Shows the record of a row to `f`, if it is there.
    #[inline]
    pub fn look_up<T>(&mut self, root: u32, rowid: i64, f: impl FnOnce(&[u8]) -> Res<T>) -> Res<Option<T>> {
        if self.count == 0 { return Ok(None) }
        let mut p = root;
        for _ in 0..40 {
            let n = self.node(p)?;
            if !n.table { return corrupt(format!("page {p} belongs to an index")) }
            let (i, hit) = n.row(rowid)?;
            if !n.leaf { p = n.child(i); continue }
            if !hit { return Ok(None) }
            let r = n.raw(i)?;
            if !r.spills() { return f(&n.data[r.body..r.end]).map(Some) }
            let n = n.clone();
            return f(&self.payload_of(&n, i)?).map(Some);
        }
        corrupt("a tree is too deep")
    }
    pub fn get(&mut self, root: u32, rowid: i64) -> Res<Option<Vec<u8>>> { self.look_up(root, rowid, |d| Ok(d.to_vec())) }
    pub fn has(&mut self, root: u32, rowid: i64) -> Res<bool> { if self.count == 0 { return Ok(false) } if self.tail_of(root)?.is_some_and(|l| l < rowid) { return Ok(false) } Ok(self.descend(root, rowid)?.1) }
    /// How many rows or keys a tree has.
    pub fn count(&mut self, root: u32) -> Res<u64> {
        if self.count == 0 { return Ok(0) }
        let (mut stack, mut sum, mut seen) = (vec![root], 0, 0);
        while let Some(p) = stack.pop() {
            seen += 1;
            if seen > self.count { return corrupt("a tree contains itself") }
            let n = self.node(p)?;
            if n.leaf || !n.table { sum += n.len() as u64 }
            if !n.leaf { stack.extend((0..=n.len()).map(|i| n.child(i))) }
        }
        Ok(sum)
    }
    /// The same, guessed from one way down.
    pub fn about(&mut self, root: u32) -> Res<u64> {
        if self.count == 0 { return Ok(0) }
        let (mut p, mut k) = (root, 1u64);
        for _ in 0..40 { let n = self.node(p)?; if n.leaf { return Ok(k.saturating_mul(n.len() as u64)) } k = k.saturating_mul(n.len() as u64 + 1); p = n.child(n.len() / 2) }
        corrupt("a tree is too deep")
    }
    /// The last row id of the table that was appended to last, if this is that one.
    #[inline]
    fn tail_of(&mut self, root: u32) -> Res<Option<i64>> { match self.tail { Some((r, p)) if r == root => { let n = self.node(p)?; if n.len() == 0 { return Ok(None) } Ok(Some(match n.keys.get() { Some(k) => (k[k.len() - 1] ^ 1 << 63) as i64, None => n.raw(n.len() - 1)?.key })) } _ => Ok(None) } }
    pub fn last_rowid(&mut self, root: u32) -> Res<Option<i64>> {
        if let Some(l) = self.tail_of(root)? { return Ok(Some(l)) }
        let mut p = root;
        for _ in 0..40 { let n = self.node(p)?; if n.leaf { let l = n.len(); return if l == 0 { Ok(None) } else { n.raw(l - 1).map(|r| Some(r.key)) } } p = n.right }
        corrupt("a tree is too deep")
    }

    // ---- writing ----

    pub(super) fn new_tree(&mut self, table: bool) -> Res<u32> { self.new_node(Node::empty(table, true, self.room)) }
    fn new_node(&mut self, n: Node) -> Res<u32> { let p = self.take_page()?; self.set_node(p, n); Ok(p) }
    /// Frees a whole tree, or all of it but the root.
    pub(super) fn drop_tree(&mut self, root: u32) -> Res<()> { self.clear(root)?; self.free_page(root) }
    pub fn clear(&mut self, root: u32) -> Res<()> {
        self.tail = None;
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
        let room = self.room;
        let n = self.edit(root)?;
        *n = Node::empty(n.table, true, room);
        Ok(())
    }
    /// For a change: brings the node in and finds out how full it is.
    #[inline]
    fn known(&mut self, p: u32) -> Res<&mut Node> { let n = self.edit(p)?; if n.live == UNKNOWN { n.live = n.measure()? } Ok(n) }
    /// Adds a row, or replaces the one with this id.
    pub fn insert(&mut self, root: u32, rowid: i64, record: &[u8]) -> Res<()> {
        let mut head = [0u8; 18];
        let k = put_varint(record.len() as u64, &mut head);
        let k = k + put_varint(rowid as u64, &mut head[k..]);
        let small = record.len() <= self.room - 35;
        // a new last row, which is the usual case
        if small && self.append(root, rowid, &head[..k], record)? { return Ok(()) }
        let (path, hit) = self.descend(root, rowid)?;
        self.put_row(root, &path, hit, rowid, &head[..k], record)
    }
    /// Adds a row, unless there is one with this id.
    pub fn insert_new(&mut self, root: u32, rowid: i64, record: &[u8]) -> Res<bool> {
        let mut head = [0u8; 18];
        let k = put_varint(record.len() as u64, &mut head);
        let k = k + put_varint(rowid as u64, &mut head[k..]);
        if record.len() <= self.room - 35 && self.append(root, rowid, &head[..k], record)? { return Ok(true) }
        let (path, hit) = self.descend(root, rowid)?;
        if hit { return Ok(false) }
        self.put_row(root, &path, false, rowid, &head[..k], record).map(|_| true)
    }
    /// Adds a row to the last leaf of the table that was appended to last, if it is the last one of that table and fits.
    #[inline]
    fn append(&mut self, root: u32, rowid: i64, head: &[u8], record: &[u8]) -> Res<bool> {
        let Some((r, p)) = self.tail else { return Ok(false) };
        if r != root { return Ok(false) }
        let n = self.node(p)?;
        let past = match n.keys.get().map(|k| k.last()) { Some(Some(k)) => *k < order(rowid), Some(None) => false, None => n.len() > 0 && n.raw(n.len() - 1)?.key < rowid };
        if !past || n.live != UNKNOWN && n.live as usize + head.len() + record.len() + 2 > n.space(p) as usize { return Ok(false) }
        let n = self.known(p)?;
        if n.live as usize + head.len() + record.len() + 2 > n.space(p) as usize { return Ok(false) }
        n.add(n.len(), 0, order(rowid), head, record);
        Ok(true)
    }
    fn put_row(&mut self, root: u32, path: &Path, hit: bool, rowid: i64, head: &[u8], record: &[u8]) -> Res<()> {
        let small = record.len() <= self.room - 35;
        let k = head.len();
        let (p, i) = path.last();
        if hit {
            let n = self.known(p)?;
            let r = n.raw(i)?;
            if !r.spills() && small && r.end - r.start == k + record.len() {
                n.data[r.start..r.start + k].copy_from_slice(head);
                n.data[r.start + k..r.end].copy_from_slice(record);
                return Ok(());
            }
            let c = n.chain(i)?;
            self.free_chain(c)?;
            self.known(p)?.remove(i)?;
        }
        if small { self.known(p)?.add(i, 0, order(rowid), head, record) } else {
            let (l, next) = self.spill(true, record)?;
            let cell = [head, &record[..l]].concat();
            self.known(p)?.add(i, 0, order(rowid), &cell, &next);
        }
        let n = self.node(p)?;
        if n.live > n.space(p) { return self.settle(path) }
        // is it the last leaf?
        if !hit && i + 1 == n.len() && (0..path.len - 1).all(|k| self.node(path.p[k]).is_ok_and(|n| path.i[k] as usize == n.len())) { self.tail = Some((root, p)) }
        Ok(())
    }
    /// Looks for a row and copies its record to `rec`. The place is good until the table is written to.
    pub fn find(&mut self, root: u32, rowid: i64, rec: &mut Vec<u8>) -> Res<Option<Found>> {
        rec.clear();
        if self.count == 0 { return Ok(None) }
        let (path, hit) = self.descend(root, rowid)?;
        if !hit { return Ok(None) }
        let (p, i) = path.last();
        let n = self.node(p)?;
        let r = n.raw(i)?;
        let whole = !r.spills();
        if whole { rec.extend_from_slice(&n.data[r.body..r.end]) } else { let n = n.clone(); rec.extend_from_slice(&self.payload_of(&n, i)?) }
        Ok(Some(Found { root, rowid, path, whole }))
    }
    /// Writes over parts of a record that was found.
    pub fn poke_at<'b>(&mut self, f: &Found, parts: impl Iterator<Item = (usize, &'b [u8])>, rec: &mut [u8]) -> Res<()> {
        if !f.whole { for (at, b) in parts { rec[at..at + b.len()].copy_from_slice(b) } return self.put_at(f, rec) }
        let (p, i) = f.path.last();
        let n = self.edit(p)?;
        for (at, b) in parts { n.poke(i, at, b)? }
        Ok(())
    }
    /// Gives a row that was found another record.
    pub fn put_at(&mut self, f: &Found, record: &[u8]) -> Res<()> {
        let mut head = [0u8; 18];
        let k = put_varint(record.len() as u64, &mut head);
        let k = k + put_varint(f.rowid as u64, &mut head[k..]);
        self.put_row(f.root, &f.path, true, f.rowid, &head[..k], record)
    }
    /// Removes a row that was found.
    pub fn drop_at(&mut self, f: &Found) -> Res<()> {
        let (p, i) = f.path.last();
        let n = self.known(p)?;
        let c = if f.whole { 0 } else { n.chain(i)? };
        n.remove(i)?;
        if c > 0 { self.free_chain(c)? }
        self.thin(p, &f.path)
    }
    pub fn delete(&mut self, root: u32, rowid: i64) -> Res<bool> {
        let (path, hit) = self.descend(root, rowid)?;
        if hit { self.drop_at(&Found { root, rowid, path, whole: false })? }
        Ok(hit)
    }
    /// After something was taken out of a leaf.
    fn thin(&mut self, p: u32, path: &Path) -> Res<()> { let n = self.node(p)?; if n.live < n.space(p) / 3 || n.len() == 0 { return self.settle(path) } Ok(()) }
    /// Goes down several indexes side by side, so that waiting for memory overlaps. Gives the way to a
    /// page for each, and that page.
    fn side_by_side(&mut self, what: &[(u32, &[Cell], &[Part])], ways: &mut [(Path, u32, bool)]) -> Res<()> {
        for (w, x) in ways.iter_mut().zip(what) { *w = (Path::new(), x.0, false) }
        let mut left = what.len();
        while left > 0 {
            for ((path, p, done), (_, key, parts)) in ways.iter_mut().zip(what) {
                if *done { continue }
                let n = self.node(*p)?;
                if n.table { return corrupt(format!("page {p} belongs to a table")) }
                if n.leaf {
                    if let Some(k) = n.keys.get() { warm(k); touch(k.as_ptr_range().end) }
                    touch(n.at.as_ptr_range().end);
                    touch(n.data.as_ptr_range().end);
                    (*done, left) = (true, left - 1);
                    continue;
                }
                let n = n.clone();
                let (i, hit) = self.place(&n, key, parts, false)?;
                // the key itself is here: the usual way finds it again
                if hit { (*done, left) = (true, left - 1); continue }
                path.push(*p, i)?;
                *p = n.child(i);
                if let Some(c) = self.peek(*p) { touch(Rc::as_ptr(c)) }
            }
        }
        Ok(())
    }
    /// Adds keys to several indexes.
    pub fn insert_keys(&mut self, what: &[(u32, &[Cell], &[Part])]) -> Res<()> {
        for what in what.chunks(4) {
            let mut ways = [const { (Path::new(), 0, false) }; 4];
            if what.len() > 1 { self.side_by_side(what, &mut ways)?; } else { ways[0].1 = what[0].0 }
            for ((path, p, _), (_, key, parts)) in ways.into_iter().zip(what) { let (path, hit) = self.seek_on(path, p, key, parts)?; if !hit { self.insert_here(path, key, parts)? } }
        }
        Ok(())
    }
    /// Takes keys out of several indexes.
    pub fn delete_keys(&mut self, what: &[(u32, &[Cell], &[Part])]) -> Res<()> {
        for what in what.chunks(4) {
            let mut ways = [const { (Path::new(), 0, false) }; 4];
            if what.len() > 1 { self.side_by_side(what, &mut ways)?; } else { ways[0].1 = what[0].0 }
            for ((path, p, _), (_, key, parts)) in ways.into_iter().zip(what) { let (path, hit) = self.seek_on(path, p, key, parts)?; if hit { self.delete_here(path)?; } }
        }
        Ok(())
    }
    /// Adds a key, which ends in the row id, to an index. `false` if it is there already.
    pub fn insert_key(&mut self, root: u32, key: &[Cell], parts: &[Part]) -> Res<bool> {
        let (path, hit) = self.seek(root, key, parts)?;
        if !hit { self.insert_here(path, key, parts)? }
        Ok(!hit)
    }
    fn insert_here(&mut self, path: Path, key: &[Cell], parts: &[Part]) -> Res<()> {
        let hit = false;
        let _ = hit;
        let mut rec = std::mem::take(&mut self.scratch);
        rec.clear();
        encode_into(key.iter(), self.old_records(), &mut rec);
        let (p, i) = path.last();
        let h = mark(key, parts);
        self.add_key(p, i, h, &rec)?;
        self.scratch = rec;
        let n = self.node(p)?;
        if n.live > n.space(p) { self.settle(&path)? }
        Ok(())
    }
    fn add_key(&mut self, p: u32, i: usize, h: u64, rec: &[u8]) -> Res<()> {
        let mut head = [0u8; 9];
        let k = put_varint(rec.len() as u64, &mut head);
        if rec.len() <= local(rec.len() as u64, self.room, false) { self.known(p)?.add(i, 0, h, &head[..k], rec); return Ok(()) }
        let (l, next) = self.spill(false, rec)?;
        let cell = [&head[..k], &rec[..l]].concat();
        self.known(p)?.add(i, 0, h, &cell, &next);
        Ok(())
    }
    /// Starts to fill an empty table with rows that come in order.
    pub fn fill(&self) -> Filler { Filler { edge: vec![Filler::fresh(true, self.room)] } }
    /// Adds a row, its record in pieces.
    #[inline]
    pub fn fill_row(&mut self, f: &mut Filler, rowid: i64, record: &[u8]) -> Res<()> {
        let mut head = [0u8; 18];
        let k = put_varint(record.len() as u64, &mut head);
        let k = k + put_varint(rowid as u64, &mut head[k..]);
        let n = &mut f.edge[0];
        if record.len() <= self.room - 35 {
            if n.live as usize + k + record.len() + 2 <= n.space(2) as usize { n.add(n.len(), 0, order(rowid), &head[..k], record); return Ok(()) }
            self.fill_next(f)?;
            f.edge[0].add(0, 0, order(rowid), &head[..k], record);
            return Ok(());
        }
        let (l, next) = self.spill(true, record)?;
        let cell = [&head[..k], &record[..l]].concat();
        if n.live as usize + cell.len() + 6 > n.space(2) as usize { self.fill_next(f)? }
        let n = &mut f.edge[0];
        n.add(n.len(), 0, order(rowid), &cell, &next);
        Ok(())
    }
    /// Puts the last leaf away and starts another.
    fn fill_next(&mut self, f: &mut Filler) -> Res<()> {
        let room = self.room;
        let full = std::mem::replace(&mut f.edge[0], Filler::fresh(true, room));
        let key = full.raw(full.len() - 1)?.key;
        let p = self.new_node(full)?;
        let mut b = [0; 9];
        let k = put_varint(key as u64, &mut b);
        if f.edge.len() == 1 { f.edge.push(Filler::fresh(false, room)) }
        let up = &mut f.edge[1];
        up.add(up.len(), p, order(key), &b[..k], &[]);
        let mut d = 1;
        while f.edge[d].live > f.edge[d].space(2) {
            // the key that is too much separates the page from the next one
            let n = &mut f.edge[d];
            let i = n.len() - 1;
            let r = n.raw(i)?;
            let (cell, h) = (n.data[r.start..r.end].to_vec(), order(r.key));
            n.right = n.left(i);
            n.remove(i)?;
            let full = std::mem::replace(n, Filler::fresh(false, room));
            let p = self.new_node(full)?;
            d += 1;
            if d == f.edge.len() { f.edge.push(Filler::fresh(false, room)) }
            let up = &mut f.edge[d];
            up.add(up.len(), p, h, &cell, &[]);
        }
        Ok(())
    }
    /// Puts the last pages away, and the top one in place.
    pub fn filled(&mut self, root: u32, f: Filler) -> Res<()> {
        let (mut below, top) = (0, f.edge.len() - 1);
        for (d, mut n) in f.edge.into_iter().enumerate() { if d > 0 { n.right = below } if d == top { self.set_node(root, n) } else { below = self.new_node(n)? } }
        if top == 0 { return Ok(()) }
        let (mut path, mut p) = (Path::new(), root);
        loop { let n = self.node(p)?; path.push(p, n.len())?; if n.leaf { break } p = n.right }
        self.settle(&path)
    }
    /// Fills an empty index with keys that come in order, each as a record and its number for searches.
    pub fn fill_index<'k>(&mut self, root: u32, keys: impl Iterator<Item = (u64, &'k [u8])>) -> Res<()> {
        // the last page of each level, the leaves first; a page that is full goes below the next level
        let room = self.room;
        let fresh = |leaf: bool| { let mut n = Node::empty(false, leaf, room); n.data.reserve(room + 1100); n.at.reserve(room / 12); let _ = n.keys.set(Vec::with_capacity(room / 12)); n };
        let mut edge = vec![fresh(true)];
        let most = local(room as u64, room, false).max((room - 12) * 64 / 255 - 23);
        for (h, rec) in keys {
            let mut head = [0u8; 9];
            let k = put_varint(rec.len() as u64, &mut head);
            let n = edge[0].len();
            if rec.len() <= most && rec.len() <= local(rec.len() as u64, room, false) { edge[0].add(n, 0, h, &head[..k], rec) } else {
                let (l, next) = self.spill(false, rec)?;
                let cell = [&head[..k], &rec[..l]].concat();
                edge[0].add(n, 0, h, &cell, &next);
            }
            let mut d = 0;
            // the key that is too much separates the page from the next one
            while edge[d].live > edge[d].space(2) {
                let n = &mut edge[d];
                let i = n.len() - 1;
                let r = n.raw(i)?;
                let (cell, h) = (n.data[r.start..r.end].to_vec(), n.keys.get().map_or(0, |k| k[i]));
                if !n.leaf { n.right = n.left(i) }
                n.remove(i)?;
                let full = std::mem::replace(n, fresh(d == 0));
                let p = self.new_node(full)?;
                d += 1;
                if d == edge.len() { edge.push(fresh(false)) }
                let up = &mut edge[d];
                up.add(up.len(), p, h, &cell, &[]);
            }
        }
        let (mut below, top) = (0, edge.len() - 1);
        for (d, mut n) in edge.into_iter().enumerate() { if d > 0 { n.right = below } if d == top { self.set_node(root, n) } else { below = self.new_node(n)? } }
        if top == 0 { return Ok(()) }
        // the last pages may have little in them
        let (mut path, mut p) = (Path::new(), root);
        loop { let n = self.node(p)?; path.push(p, n.len())?; if n.leaf { break } p = n.right }
        self.settle(&path)
    }
    /// Puts a key in place of another, often in the same place.
    pub fn change_key(&mut self, root: u32, old: &[Cell], new: &[Cell], parts: &[Part]) -> Res<()> {
        let (path, hit) = self.seek(root, old, parts)?;
        let (p, i) = path.last();
        let h = mark(new, parts);
        let n = self.node(p)?;
        if hit && n.leaf && i > 0 && n.keys.get().is_some_and(|k| i + 1 < k.len() && k[i - 1] < h && h < k[i + 1]) && !n.raw(i)?.spills() {
            let mut rec = std::mem::take(&mut self.scratch);
            rec.clear();
            encode_into(new.iter(), self.old_records(), &mut rec);
            if rec.len() <= local(rec.len() as u64, self.room, false) {
                let mut head = [0u8; 9];
                let k = put_varint(rec.len() as u64, &mut head);
                self.known(p)?.put(i, h, &head[..k], &rec)?;
                self.scratch = rec;
                let n = self.node(p)?;
                return if n.live > n.space(p) { self.settle(&path) } else { self.thin(p, &path) };
            }
        }
        if hit { self.delete_key(root, old, parts)?; }
        self.insert_key(root, new, parts)?;
        Ok(())
    }
    pub fn delete_key(&mut self, root: u32, key: &[Cell], parts: &[Part]) -> Res<bool> {
        let (path, hit) = self.seek(root, key, parts)?;
        if hit { self.delete_here(path) } else { Ok(false) }
    }
    fn delete_here(&mut self, mut path: Path) -> Res<bool> {
        let (p, i) = path.last();
        let n = self.known(p)?;
        let (c, leaf, mut q) = (n.chain(i)?, n.leaf, if n.leaf { 0 } else { n.child(i) });
        if c > 0 { self.free_chain(c)? }
        if leaf { self.known(p)?.remove(i)?; self.thin(p, &path)?; return Ok(true) }
        // the key before it, which is in a leaf, takes its place
        loop { let n = self.node(q)?; path.push(q, n.len())?; if n.leaf { break } q = n.right }
        let n = self.node(q)?.clone();
        if n.len() == 0 { return corrupt(format!("page {q} is empty")) }
        let l = n.len() - 1;
        let r = n.raw(l)?;
        let to = self.known(p)?;
        let left = to.left(i);
        to.remove(i)?;
        let h = match (n.keys.get(), to.keys.get().is_some()) { (Some(k), _) => k[l], (None, true) => { to.keys.take(); 0 } _ => 0 };
        to.add(i, left, h, &n.data[r.start..r.end], &[]);
        drop(n);
        self.known(q)?.remove(l)?;
        self.settle(&path)?;
        Ok(true)
    }
    /// Makes every page on the way to the root neither too full nor too empty.
    fn settle(&mut self, path: &Path) -> Res<()> {
        self.shape += 1;
        if self.tail.is_some_and(|t| t.0 == path.p[0]) { self.tail = None }
        let all = path.all();
        // did a page below go away? A page further up that has little in it because it is new may stay so
        let mut shrunk = true;
        for d in (0..all.len()).rev() {
            let (p, place) = all[d];
            let n = self.node(p)?;
            let (used, space) = (n.measure()?, n.space(p));
            if d > 0 {
                if used <= space && (used >= space / 3 || !shrunk) && n.len() > 0 { shrunk = false; continue }
                let (up, at) = all[d - 1];
                let before = self.node(up)?.len();
                let n = self.node(p)?;
                let end = place + 1 == n.len();
                let last = end && at == self.node(up)?.len();
                let n = self.node(p)?;
                // a row added after all others: the page stays full, and the row starts the next one
                if used > space && n.table && n.leaf && place + 1 == n.len() && n.len() > 1 && at == self.node(up)?.len() {
                    let n = self.node(p)?.clone();
                    let mut new = Node::empty(true, true, self.room);
                    new.take(&n, place, 0)?;
                    let key = n.raw(place - 1)?.key;
                    drop(n);
                    self.known(p)?.remove(place)?;
                    let q = self.new_node(new)?;
                    let mut b = [0; 9];
                    let k = put_varint(key as u64, &mut b);
                    let u = self.known(up)?;
                    u.add(at, p, order(key), &b[..k], &[]);
                    u.right = q;
                    shrunk = false;
                    continue;
                }
                                if !last && used > space && self.halve(up, at, p)? { shrunk = false; continue }
                self.spread(up, at)?;
                shrunk = self.node(up)?.len() < before;
                continue;
            }
            if used > space {
                // the root keeps its page, so what it holds moves one level down
                let n = self.edit(p)?;
                let mut top = Node::empty(n.table, false, n.room as usize);
                let old = std::mem::replace(n, Node::empty(false, true, 0));
                let below = self.new_node(old)?;
                top.right = below;
                *self.edit(p)? = top;
                self.spread(p, 0)?;
            }
            // one child left: its contents move up, if they fit
            loop {
                let n = self.node(p)?;
                if n.leaf || n.len() > 0 { break }
                let c = n.right;
                let k = self.node(c)?;
                if k.measure()? > k.space(p) { break }
                let k = (**k).clone();
                self.set_node(p, k);
                self.free_page(c)?;
            }
        }
        Ok(())
    }
    /// Moves the second half of a leaf that is a little too full to a page of its own. `false` if that
    /// does not make two good pages.
    fn halve(&mut self, parent: u32, at: usize, p: u32) -> Res<bool> {
        let n = self.node(p)?;
        if !n.leaf || n.len() < 8 { return Ok(false) }
        let (h, space) = (n.len() / 2, n.space(2));
        // the key in the middle of an index page goes up; a table's leaves have every row
        let from = h + !n.table as usize;
        let (mut right, used) = (0, n.measure()?);
        for i in from..n.len() { right += n.weigh(&n.raw(i)?) }
        let r = n.raw(if n.table { h - 1 } else { h })?;
        let left = used - right - if n.table { 0 } else { n.weigh(&r) };
        if left.max(right) > space || left.min(right) < space / 3 { return Ok(false) }
        let (cell, key) = if n.table { let mut b = [0; 9]; let k = put_varint(r.key as u64, &mut b); (b[..k].to_vec(), Some(order(r.key))) } else { (n.data[r.start..r.end].to_vec(), n.keys.get().map(|k| k[h])) };
        let n = self.known(p)?;
        let (mut list, mut data) = (Vec::with_capacity(n.len() + 16), Vec::with_capacity(n.data.capacity()));
        list.extend_from_slice(&n.at[from..]);
        data.extend_from_slice(&n.data);
        let keys = OnceCell::new();
        if let Some(k) = n.keys.get_mut() { let mut v = Vec::with_capacity(list.capacity()); v.extend_from_slice(&k[from..]); let _ = keys.set(v); k.truncate(h) }
        n.at.truncate(h);
        n.live = left;
        let new = Node { table: n.table, leaf: true, right: 0, room: n.room, data, at: list, live: right, keys, asked: Flag::new(1) };
        let q = self.new_node(new)?;
        let up = self.known(parent)?;
        if key.is_none() { up.keys.take(); }
        up.add(at, p, key.unwrap_or(0), &cell, &[]);
        up.set_child(at + 1, q);
        Ok(true)
    }
    /// Shares the cells of child `i` of `parent` and its neighbours evenly among as many pages as
    /// they need.
    fn spread(&mut self, parent: u32, i: usize) -> Res<()> {
        let up = self.known(parent)?;
        let kids = up.len();
        let a = i.saturating_sub(1).min(kids.saturating_sub(2));
        let b = (a + 2).min(kids);
        let mut pages: Vec<u32> = (a..=b).map(|k| up.child(k)).collect();
        let mut old = vec![];
        for p in &pages { old.push(self.node(*p)?.clone()) }
        let (table, leaf) = (old[0].table, old[0].leaf);
        if let Some(k) = old.iter().position(|n| n.table != table || n.leaf != leaf) { return corrupt(format!("page {} is at the wrong level", pages[k])) }
        // what separates them stays in order with the rest; but a table's leaves have every row, so there it goes
        let seps = self.node(parent)?.clone();
        let drop_between = table && leaf;
        let mut all: Vec<(&Node, u32)> = vec![];
        for (k, n) in old.iter().enumerate() { all.extend((0..n.len()).map(|i| (&**n, i as u32))); if k < b - a && !drop_between { all.push((&*seps, (a + k) as u32)) } }
        let shape = Node::empty(table, leaf, self.room);
        let space = shape.space(2) as usize;
        let mut w = Vec::with_capacity(all.len());
        for (n, i) in &all { let r = n.raw(*i as usize)?; w.push(shape.weigh(&r) as usize) }
        let grows = i >= kids && all.len() > 1 && w.iter().sum::<usize>() > space * 2;
        let cuts = cut(&w, space, !drop_between, grows);
        // the child to the left of a cell: a separator has the last child of the page before it
        let left = |k: usize| -> u32 { let (n, i) = all[k]; if leaf { 0 } else if std::ptr::eq(n, &*seps) { old[i as usize - a].right } else { n.left(i as usize) } };
        while pages.len() < cuts.len() { let p = self.new_node(Node::empty(table, leaf, self.room))?; pages.push(p) }
        let last = old[old.len() - 1].right;
        let (mut at, count) = (0, cuts.len());
        let mut up: Vec<(u32, Vec<u8>, Option<u64>)> = vec![];
        for (k, end) in cuts.into_iter().enumerate() {
            let mut n = Node::empty(table, leaf, self.room);
            n.data.reserve(self.room + self.room / 2);
            n.at.reserve(end - at + 16);
            if all[at..end].iter().all(|(n, _)| n.keys.get().is_some()) { let _ = n.keys.set(Vec::with_capacity(end - at + 16)); }
            for (j, (m, i)) in all[at..end].iter().enumerate() { n.take(m, *i as usize, left(at + j))? }
            at = end;
            if k + 1 < count {
                if drop_between { let key = all[end - 1].0.raw(all[end - 1].1 as usize)?.key; let mut b = [0; 9]; let l = put_varint(key as u64, &mut b); up.push((pages[k], b[..l].to_vec(), Some(order(key)))) } else {
                    let (m, i) = all[end];
                    let r = m.raw(i as usize)?;
                    n.right = left(end);
                    up.push((pages[k], m.data[r.start..r.end].to_vec(), m.keys.get().map(|k| k[i as usize])));
                    at += 1;
                }
            } else if !leaf { n.right = last }
            self.set_node(pages[k], n);
        }
        drop(all);
        drop((seps, old));
        for p in pages.drain(count..).collect::<Vec<_>>() { self.free_page(p)? }
        let n = self.known(parent)?;
        for _ in a..b { n.remove(a)? }
        n.set_child(a, pages[count - 1]);
        for (k, (p, cell, key)) in up.iter().enumerate() { if key.is_none() { n.keys.take(); } n.add(a + k, *p, key.unwrap_or(0), cell, &[]) }
        Ok(())
    }
}

/// The way down a tree: pages, and places in them.
/// The last page of each level of a table that is being filled, the leaves first.
pub struct Filler { edge: Vec<Node> }
impl Filler {
    fn fresh(leaf: bool, room: usize) -> Node {
        let mut n = Node::empty(true, leaf, room);
        n.data.reserve(room + 64);
        n.at.reserve(room / 24);
        if let Some(k) = n.keys.get_mut() { k.reserve(room / 24) }
        n
    }
}

/// A row that was looked for and found.
pub struct Found { root: u32, rowid: i64, path: Path, /** is no part of it elsewhere? */ whole: bool }

struct Path { p: [u32; 20], i: [u16; 20], len: usize }
impl Path {
    const fn new() -> Path { Path { p: [0; 20], i: [0; 20], len: 0 } }
    #[inline]
    fn push(&mut self, p: u32, i: usize) -> Res<()> { if self.len == 20 || i > u16::MAX as usize { return corrupt("a tree is too deep") } (self.p[self.len], self.i[self.len]) = (p, i as u16); self.len += 1; Ok(()) }
    fn last(&self) -> (u32, usize) { (self.p[self.len - 1], self.i[self.len - 1] as usize) }
    fn all(&self) -> Vec<(u32, usize)> { (0..self.len).map(|k| (self.p[k], self.i[k] as usize)).collect() }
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
            self.at[l].1 = n.len();
            if n.leaf { return self.prev_up() }
            p = n.right;
        }
    }
    /// After the end of a leaf: on to the next item, which may be further up.
    fn settle(&mut self, f: &mut File) -> Res<()> {
        while let Some((n, i)) = self.at.last() {
            if *i < n.len() {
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
        while let Some((_, i)) = self.at.last_mut() { if *i > 0 { *i -= 1; return Ok(()) } self.at.pop(); }
        Ok(())
    }
    pub fn first(&mut self, f: &mut File, root: u32) -> Res<()> { self.at.clear(); if f.count == 0 { return Ok(()) } self.left(f, root) }
    pub fn last(&mut self, f: &mut File, root: u32) -> Res<()> { self.at.clear(); if f.count == 0 { return Ok(()) } self.right(f, root) }
    #[inline]
    pub fn next(&mut self, f: &mut File) -> Res<()> {
        let Some((n, i)) = self.at.last_mut() else { return Ok(()) };
        *i += 1;
        if n.leaf { if *i < n.len() { return Ok(()) } return self.settle(f) }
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
            let i = n.row(id)?.0;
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
            let a = f.place(&n, key, parts, past)?.0;
            self.at[l].1 = a;
            if n.leaf { return self.settle(f) }
            p = n.child(a);
        }
    }
    /// The leaf of a table that this is in, and the place there.
    pub fn leaf(&self) -> Option<(Rc<Node>, usize)> { self.at.last().map(|(n, i)| (n.clone(), *i)) }
    /// The node of an index that this is in, the place there, and the end of the keys there that
    /// start with `stop` or come before it. `None`: that takes looking at the keys.
    pub fn stretch(&self, stop: &[Cell], parts: &[Part]) -> Res<Option<(Rc<Node>, usize, usize)>> {
        let Some((n, i)) = self.at.last() else { return Ok(None) };
        let most = if n.leaf { n.len() } else { i + 1 };
        if stop.is_empty() { return Ok(Some((n.clone(), *i, most))) }
        let (_, top, sure) = marks(stop, parts);
        if !sure { return Ok(None) }
        let k = &n.keys(parts)?[..most];
        // often all of them
        let end = if k[most - 1] <= top { most } else { k.partition_point(|x| *x <= top) };
        Ok(Some((n.clone(), *i, end)))
    }
    /// Skips to a place in this node.
    pub fn skip_to(&mut self, i: usize) { if let Some(x) = self.at.last_mut() { x.1 = i } }
    /// On to the next leaf.
    pub fn next_leaf(&mut self, f: &mut File) -> Res<()> { if let Some((n, i)) = self.at.last_mut() { *i = n.len(); } self.settle(f) }
    pub fn rowid(&self) -> i64 { self.at.last().map_or(0, |(n, i)| n.raw(*i).map_or(0, |r| r.key)) }
    /// Looks at the record or key here.
    #[inline]
    pub fn with<T>(&self, f: &File, g: impl FnOnce(&[u8]) -> Res<T>) -> Res<T> { let Some((n, i)) = self.at.last() else { return corrupt("a cursor is nowhere") }; f.show(n, *i, g) }
    /// Shows the rows or keys from here on to `f`, until it says `false` or the end of this node
    /// comes. Returns whether `f` stopped it. The cursor is then at the last one shown.
    #[inline]
    pub fn run(&mut self, f: &File, mut g: impl FnMut(i64, &[u8]) -> Res<bool>) -> Res<bool> {
        let Some((n, i)) = self.at.last_mut() else { return Ok(false) };
        let last = if n.leaf { n.len() } else { *i + 1 };
        while *i < last {
            let r = n.raw(*i)?;
            let go = if r.spills() { g(r.key, &f.payload_of(n, *i)?)? } else { g(r.key, &n.data[r.body..r.end])? };
            if !go { return Ok(true) }
            *i += 1;
        }
        *i = last - 1;
        Ok(false)
    }
    /// Looks at the row id and the record here.
    #[inline]
    pub fn row<T>(&self, f: &File, g: impl FnOnce(i64, &[u8]) -> Res<T>) -> Res<T> {
        let Some((n, i)) = self.at.last() else { return corrupt("a cursor is nowhere") };
        let r = n.raw(*i)?;
        if r.spills() { g(r.key, &f.payload_of(n, *i)?) } else { g(r.key, &n.data[r.body..r.end]) }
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
