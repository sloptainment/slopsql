//! Statements of SQLite's dialect.
use crate::sqlite::Cell;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Op { Or, And, Eq, Ne, Is, IsNot, Lt, Le, Gt, Ge, BitAnd, BitOr, Shl, Shr, Add, Sub, Mul, Div, Rem, Concat, Arrow, Arrow2 }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Un { Neg, Plus, Not, BitNot }

/// An expression and where it starts and ends in the text.
#[derive(Clone, Debug)]
pub struct Expr { pub k: Ex, pub at: (usize, usize) }
#[derive(Clone, Debug)]
pub enum Ex {
    Lit(Cell),
    /// up to three names; the last one may have been in double quotes, and then can be a string
    Id(Vec<String>, bool),
    Bind(usize),
    Un(Un, Box<Expr>),
    Bin(Op, Box<Expr>, Box<Expr>),
    Collate(Box<Expr>, String),
    Cast(Box<Expr>, String),
    /// LIKE, GLOB, REGEXP or MATCH: negated?, name, text, pattern, escape
    Like(bool, String, Box<Expr>, Box<Expr>, Option<Box<Expr>>),
    /// IS NULL, or IS NOT NULL if true
    Null(bool, Box<Expr>),
    Between(bool, Box<Expr>, Box<Expr>, Box<Expr>),
    In(bool, Box<Expr>, Set),
    Case(Option<Box<Expr>>, Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Call(Box<Call>),
    Sub(Rc<Select>),
    Exists(Rc<Select>),
    Row(Vec<Expr>),
    /// for triggers: what to do, and the message
    Raise(Conflict, Option<Box<Expr>>),
}
#[derive(Clone, Debug)]
pub enum Set { List(Vec<Expr>), Query(Rc<Select>), Table(Option<String>, String, Option<Vec<Expr>>) }
#[derive(Clone, Debug)]
pub struct Call { pub name: String, pub distinct: bool, pub star: bool, pub args: Vec<Expr>, pub order: Vec<Term>, pub filter: Option<Expr>, pub over: Option<Over> }
#[derive(Clone, Debug)]
pub enum Over { Name(String), Window(Window) }
#[derive(Clone, Debug, Default)]
pub struct Window { pub base: Option<String>, pub partition: Vec<Expr>, pub order: Vec<Term>, pub frame: Option<Frame> }
#[derive(Clone, Debug)]
pub struct Frame { pub unit: Unit, pub from: Bound, pub to: Bound, pub exclude: Exclude }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Unit { Rows, Range, Groups }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Exclude { None, Current, Group, Ties }
#[derive(Clone, Debug)]
pub enum Bound { Start, Before(Box<Expr>), Current, After(Box<Expr>), End }
/// A term of ORDER BY: descending?, and NULLs first if that was said.
#[derive(Clone, Debug)]
pub struct Term { pub e: Expr, pub desc: bool, pub nulls: Option<bool> }

#[derive(Clone, Debug, Default)]
pub struct Select { pub with: Vec<Cte>, pub recursive: bool, pub first: Core, pub rest: Vec<(Compound, Core)>, pub order: Vec<Term>, pub limit: Option<Expr>, pub offset: Option<Expr> }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Compound { Union, UnionAll, Except, Intersect }
#[derive(Clone, Debug)]
pub struct Cte { pub name: String, pub cols: Vec<String>, pub q: Rc<Select> }
#[derive(Clone, Debug)]
pub enum Core {
    Values(Vec<Vec<Expr>>),
    Query(Box<Query>),
}
impl Default for Core { fn default() -> Self { Core::Values(vec![]) } }
#[derive(Clone, Debug)]
pub struct Query { pub distinct: bool, pub cols: Vec<Out>, pub from: Option<From>, pub filter: Option<Expr>, pub group: Vec<Expr>, pub having: Option<Expr>, pub windows: Vec<(String, Window)> }
#[derive(Clone, Debug)]
pub enum Out { Star, Of(String), Expr(Expr, Option<String>) }
#[derive(Clone, Debug)]
pub enum From {
    Table { db: Option<String>, name: String, args: Option<Vec<Expr>>, alias: Option<String>, hint: Hint },
    Query(Rc<Select>, Option<String>),
    Join(Box<From>, Box<From>, Join, On),
}
#[derive(Clone, Debug, PartialEq)]
pub enum Hint { None, By(String), Not }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Join { Inner, Cross, Left, Right, Full }
#[derive(Clone, Debug)]
pub enum On { None, Natural, Expr(Expr), Using(Vec<String>) }

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Conflict { Rollback, Abort, Fail, Ignore, Replace }

#[derive(Clone, Debug)]
pub struct Column { pub name: String, pub ty: String, pub cons: Vec<(Option<String>, ColCon)> }
#[derive(Clone, Debug)]
pub enum ColCon {
    /// descending?, conflict, AUTOINCREMENT?
    Primary(bool, Option<Conflict>, bool), NotNull(Option<Conflict>), Unique(Option<Conflict>), Check(Expr), Default(Expr), Collate(String), References(Foreign),
    /// stored?
    Generated(Expr, bool),
}
#[derive(Clone, Debug)]
pub struct Foreign { pub cols: Vec<String>, pub table: String, pub refs: Vec<String>, pub delete: Action, pub update: Action, pub deferred: bool }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Action { None, Restrict, Null, Default, Cascade }
#[derive(Clone, Debug)]
pub enum TabCon { Primary(Vec<Term>, Option<Conflict>, bool), Unique(Vec<Term>, Option<Conflict>), Check(Expr), Foreign(Foreign) }

#[derive(Clone, Debug)]
pub struct Insert { pub with: Vec<Cte>, pub recursive: bool, pub or: Option<Conflict>, pub db: Option<String>, pub table: String, pub alias: Option<String>, pub cols: Vec<String>, /** `None`: DEFAULT VALUES */ pub from: Option<Rc<Select>>, pub upserts: Vec<Upsert>, pub ret: Vec<Out> }
/// ON CONFLICT: the target and its WHERE, and for DO UPDATE the SET and its WHERE.
#[derive(Clone, Debug)]
pub struct Upsert { pub on: Vec<Term>, pub filter: Option<Expr>, pub set: Option<(Vec<Assign>, Option<Expr>)> }
pub type Assign = (Vec<String>, Expr);
#[derive(Clone, Debug)]
pub struct Update { pub with: Vec<Cte>, pub recursive: bool, pub or: Option<Conflict>, pub db: Option<String>, pub table: String, pub alias: Option<String>, pub hint: Hint, pub set: Vec<Assign>, pub from: Option<From>, pub filter: Option<Expr>, pub ret: Vec<Out>, pub order: Vec<Term>, pub limit: Option<Expr>, pub offset: Option<Expr> }
#[derive(Clone, Debug)]
pub struct Delete { pub with: Vec<Cte>, pub recursive: bool, pub db: Option<String>, pub table: String, pub alias: Option<String>, pub hint: Hint, pub filter: Option<Expr>, pub ret: Vec<Out>, pub order: Vec<Term>, pub limit: Option<Expr>, pub offset: Option<Expr> }
#[derive(Clone, Debug)]
pub struct Trigger { pub name: String, pub time: Time, pub event: Event, pub table: String, pub when: Option<Expr>, pub body: Vec<Stmt> }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Time { Before, After, Instead }
#[derive(Clone, Debug, PartialEq)]
pub enum Event { Insert, Delete, Update(Vec<String>) }

#[derive(Clone, Debug)]
pub struct CreateTable { pub temp: bool, pub quiet: bool, pub db: Option<String>, pub name: String, pub cols: Vec<Column>, pub cons: Vec<(Option<String>, TabCon)>, pub without: bool, pub strict: bool, pub query: Option<Rc<Select>> }
#[derive(Clone, Debug)]
pub struct CreateIndex { pub unique: bool, pub quiet: bool, pub db: Option<String>, pub name: String, pub table: String, pub cols: Vec<Term>, pub filter: Option<Expr> }

#[derive(Clone, Debug)]
pub enum Stmt {
    Select(Rc<Select>), Insert(Insert), Update(Update), Delete(Delete),
    CreateTable(CreateTable), CreateIndex(CreateIndex),
    CreateView { temp: bool, quiet: bool, db: Option<String>, name: String, cols: Vec<String>, q: Rc<Select> },
    CreateTrigger { temp: bool, quiet: bool, db: Option<String>, t: Box<Trigger> },
    /// kind, IF EXISTS, database, name
    Drop(&'static str, bool, Option<String>, String),
    Alter(Option<String>, String, Alter),
    /// deferred, immediate or exclusive
    Begin(u8), Commit, Rollback(Option<String>), Savepoint(String), Release(String),
    Pragma(Option<String>, String, Option<String>),
    Attach(Expr, Expr), Detach(Expr),
    Vacuum(Option<String>, Option<Expr>), Analyze(Option<String>), Reindex(Option<String>),
    /// QUERY PLAN?
    Explain(bool, Box<Stmt>),
}
#[derive(Clone, Debug)]
pub enum Alter { Rename(String), RenameColumn(String, String), /** and its text */ Add(Column, String), Drop(String) }

impl Expr {
    /// Shows this expression and those in it, but not those in queries, to `f`.
    pub fn each(&self, f: &mut dyn FnMut(&Expr)) {
        f(self);
        match &self.k {
            Ex::Un(_, a) | Ex::Collate(a, _) | Ex::Cast(a, _) | Ex::Null(_, a) => a.each(f),
            Ex::Bin(_, a, b) => { a.each(f); b.each(f) }
            Ex::Like(_, _, a, b, c) => { a.each(f); b.each(f); if let Some(c) = c { c.each(f) } }
            Ex::Between(_, a, b, c) => { a.each(f); b.each(f); c.each(f) }
            Ex::In(_, a, s) => { a.each(f); if let Set::List(v) = s { for x in v { x.each(f) } } }
            Ex::Case(a, v, b) => { if let Some(a) = a { a.each(f) } for (x, y) in v { x.each(f); y.each(f) } if let Some(b) = b { b.each(f) } }
            Ex::Call(c) => { for x in &c.args { x.each(f) } for t in &c.order { t.e.each(f) } if let Some(x) = &c.filter { x.each(f) } }
            Ex::Row(v) => for x in v { x.each(f) },
            _ => {}
        }
    }
    pub fn has_query(&self) -> bool { let mut y = false; self.each(&mut |e| y |= matches!(e.k, Ex::Sub(_) | Ex::Exists(_) | Ex::In(_, _, Set::Query(_) | Set::Table(..)))); y }
}
