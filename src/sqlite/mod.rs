//! SQLite's database files, read and written in place.
//!
//! A `File` is one connection: it takes SQLite's locks, rolls back or recovers what a crashed
//! writer left, and commits through a rollback journal that SQLite can roll back in turn. Above
//! that are the b-trees of tables and indexes (`btree`) and the schema table.
//!
//! What it does not do yet: share a file in WAL mode with other open connections (it then reports
//! the database as busy), write UTF-16 databases, and virtual tables.
mod btree;
mod lock;
mod pager;
mod record;
pub use btree::{Cursor, Filler, Found, Node};
pub use pager::File;
pub use record::{copy_runs, From as Piece, body, columns, compare, compare_keys, compare_start, compose, decode, encode, encode_into, exact, hint, layout, record_mark, patch, same_room, sort_mark, value, whole_number, Cell, Collation, Part};

pub type Res<T> = Result<T, Error>;
#[derive(Debug)]
pub enum Error {
    /// another connection has the lock
    Busy,
    /// the file is not a valid database
    Corrupt(String),
    /// the file is something else
    Stranger,
    /// valid, but more than this can do
    Unsupported(&'static str),
    Io(std::io::Error),
}
impl From<std::io::Error> for Error { fn from(e: std::io::Error) -> Self { Error::Io(e) } }
impl std::error::Error for Error {}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self { Error::Busy => f.write_str("database is locked"), Error::Corrupt(m) => write!(f, "database disk image is malformed: {m}"), Error::Stranger => f.write_str("file is not a database"), Error::Unsupported(m) => write!(f, "{m} is not supported yet"), Error::Io(e) => e.fmt(f) }
    }
}
fn corrupt<T>(m: impl Into<String>) -> Res<T> { Err(Error::Corrupt(m.into())) }

/// A row of the schema table.
#[derive(Clone, Default, Debug, PartialEq)]
pub struct Entry { pub rowid: i64, pub kind: String, pub name: String, pub table: String, pub root: u32, pub sql: Option<String> }

impl File {
    pub fn schema(&mut self) -> Res<Vec<Entry>> {
        let mut out = vec![];
        self.scan(1, &mut |rowid, r| {
            let c = decode(r)?;
            let text = |i: usize| match c.get(i) { Some(Cell::Text(s)) => Some(String::from_utf8_lossy(s).into_owned()), _ => None };
            let (Some(kind), Some(name), Some(table)) = (text(0), text(1), text(2)) else { return corrupt("a schema row without a name") };
            let root = match c.get(3) { Some(Cell::Int(i)) => u32::try_from(*i).or_else(|_| corrupt("a bad root page"))?, _ => 0 };
            out.push(Entry { rowid, kind, name, table, root, sql: text(4) });
            Ok(true)
        })?;
        Ok(out)
    }
    /// Adds a table or index with a new, empty b-tree, and returns its root page.
    pub fn create(&mut self, kind: &str, name: &str, table: &str, sql: Option<&str>) -> Res<u32> {
        // another program may have made the file and left these to the first table
        for (at, v) in [(44, 4), (56, 1)] { if self.field(at) == 0 { self.set_field(at, v) } }
        let root = match kind { "table" | "index" => self.new_tree(kind == "table" && !sql.is_some_and(|s| super::lite::without_rowid(s)))?, _ => 0 };
        let t = |s: &str| Cell::Text(s.as_bytes().into());
        let r = encode(&[t(kind), t(name), t(table), Cell::Int(root as i64), sql.map_or(Cell::Null, t)], self.old_records());
        let id = self.last_rowid(1)?.map_or(1, |i| i + 1);
        self.insert(1, id, &r)?;
        self.schema_changed()?;
        Ok(root)
    }
    /// Removes one row of the schema and its b-tree.
    pub fn drop_entry(&mut self, e: &Entry) -> Res<()> { if e.root > 0 { self.drop_tree(e.root)? } self.delete(1, e.rowid).map(|_| ()) }
    /// Removes a table with its indexes, or one index.
    pub fn drop(&mut self, name: &str) -> Res<bool> {
        let mut hit = false;
        for e in self.schema()? {
            if e.name.eq_ignore_ascii_case(name) || (e.table.eq_ignore_ascii_case(name) && e.kind != "table") {
                if e.root > 0 { self.drop_tree(e.root)? }
                self.delete(1, e.rowid)?;
                hit = true;
            }
        }
        if hit { self.schema_changed()? }
        Ok(hit)
    }
}
