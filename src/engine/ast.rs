//! What the engine works on: the parse tree with the syntax boiled off.
use super::value::{Type, Value};

#[derive(Clone, Debug)]
pub struct Expr { pub pos: usize, pub kind: ExprKind }

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Op { Eq, Ne, Lt, Le, Gt, Ge, Add, Sub, Mul, Div, Mod, Pow, Concat }

#[derive(Clone, Debug)]
pub enum ExprKind {
    Lit(Value, Type),
    /// the nth `?`, from 0
    Arg(usize),
    Column(Vec<String>),
    Default,
    Row(Vec<Expr>),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    Bin(Op, Box<Expr>, Box<Expr>),
    /// IS NULL
    IsNull(Box<Expr>),
    /// IS TRUE / FALSE / UNKNOWN
    IsTruth(Box<Expr>, Option<bool>),
    Distinct(Box<Expr>, Box<Expr>),
    InList(Box<Expr>, Vec<Expr>),
    /// `= ANY (query)` and friends; IN is `= ANY`
    Quantified(Box<Expr>, Op, bool, Box<Query>),
    Exists(Box<Query>),
    Scalar(Box<Query>),
    Case(Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Cast(Box<Expr>, Type),
    Call(String, Vec<Expr>),
    Agg(Box<Agg>),
    Window(Box<Expr>, Box<Window>),
    Grouping(Vec<Expr>),
}

#[derive(Clone, Debug)]
pub struct Agg { pub name: String, pub args: Vec<Expr>, pub distinct: bool, pub filter: Option<Expr>, pub order: Vec<Order> }

#[derive(Clone, Debug)]
pub struct Order { pub expr: Expr, pub desc: bool, pub nulls_first: Option<bool> }

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Unit { Rows, Range, Groups }
#[derive(Clone, Debug)]
pub enum Bound { Start, Preceding(Expr), Current, Following(Expr), End }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Exclude { None, Current, Group, Ties }
#[derive(Clone, Debug)]
pub struct Frame { pub unit: Unit, pub from: Bound, pub to: Bound, pub exclude: Exclude }
#[derive(Clone, Debug, Default)]
pub struct Window { pub base: Option<String>, pub partition: Vec<Expr>, pub order: Vec<Order>, pub frame: Option<Frame> }

#[derive(Clone, Debug)]
pub struct Query { pub with: Vec<Cte>, pub recursive: bool, pub body: Body, pub order: Vec<Order>, pub limit: Option<Expr>, pub offset: Option<Expr>, pub ties: bool }
#[derive(Clone, Debug)]
pub struct Cte { pub name: String, pub cols: Vec<String>, pub query: Query }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum SetOp { Union, Except, Intersect }
#[derive(Clone, Debug)]
pub enum Body {
    Select(Box<Select>),
    Values(Vec<Vec<Expr>>),
    Table(String, usize),
    Set(SetOp, bool, Box<Query>, Box<Query>),
    Nested(Box<Query>),
}
#[derive(Clone, Debug)]
pub enum Item { Star(Option<String>, usize), Expr(Expr, Option<String>) }
#[derive(Clone, Debug)]
pub enum Group { Exprs(Vec<Expr>), Rollup(Vec<Vec<Expr>>), Cube(Vec<Vec<Expr>>), Sets(Vec<Group>) }
#[derive(Clone, Debug, Default)]
pub struct Select {
    pub distinct: bool, pub distinct_on: Vec<Expr>, pub items: Vec<Item>, pub from: Vec<From>, pub filter: Option<Expr>,
    pub group: Option<Vec<Group>>, pub having: Option<Expr>, pub windows: Vec<(String, Window)>,
}
#[derive(Clone, Debug, Default)]
pub struct Alias { pub name: Option<String>, pub cols: Vec<String> }
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum JoinKind { Inner, Left, Right, Full }
#[derive(Clone, Debug)]
pub enum On { None, Expr(Expr), Using(Vec<String>), Natural }
#[derive(Clone, Debug)]
pub enum From {
    Table(String, Alias, usize),
    Query(Box<Query>, Alias, bool),
    Call(String, Vec<Expr>, Alias, usize),
    Join(Box<From>, Box<From>, JoinKind, On),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Action { NoAction, Restrict, Cascade, SetNull, SetDefault }
#[derive(Clone, Debug)]
pub struct ForeignKey { pub cols: Vec<String>, pub table: String, pub refs: Vec<String>, pub delete: Action, pub update: Action }
#[derive(Clone, Debug)]
pub enum Constraint { Unique(Vec<String>, bool), Check(Expr, String), Foreign(ForeignKey) }
#[derive(Clone, Debug)]
pub struct Column { pub name: String, pub ty: Type, pub default: Option<Expr>, pub not_null: bool, pub identity: Option<bool>, pub generated: Option<Expr> }
#[derive(Clone, Debug)]
pub enum Alter {
    Add(Column, Vec<(Option<String>, Constraint)>), Drop(String, bool), Constraint(Option<String>, Constraint), DropConstraint(String),
    Rename(String), RenameColumn(String, String), Default(String, Option<Expr>), NotNull(String, bool), Type(String, Type),
}

#[derive(Clone, Debug)]
pub enum Source { Query(Query), Defaults }
#[derive(Clone, Debug)]
pub struct Conflict { pub cols: Vec<String>, pub update: Option<(Vec<Assign>, Option<Expr>)> }
#[derive(Clone, Debug)]
pub struct Assign { pub cols: Vec<String>, pub value: Expr, pub pos: usize }
#[derive(Clone, Debug)]
pub enum MergeAct { Update(Vec<Assign>), Delete, Insert(Vec<String>, Vec<Expr>) }

#[derive(Clone, Debug)]
pub enum Stmt {
    Query(Query),
    CreateTable { name: String, cols: Vec<Column>, constraints: Vec<(Option<String>, Constraint)>, if_not_exists: bool },
    CreateTableAs { name: String, cols: Vec<String>, query: Query, data: bool, if_not_exists: bool },
    CreateView { name: String, cols: Vec<String>, query: Query, replace: bool },
    CreateIndex { unique: bool, name: String, table: String, cols: Option<Vec<String>>, if_not_exists: bool },
    Drop { kind: &'static str, names: Vec<String>, if_exists: bool, cascade: bool },
    Alter { table: String, action: Alter },
    Insert { table: String, alias: Option<String>, cols: Vec<String>, source: Source, conflict: Option<Conflict>, returning: Vec<Item>, user_value: bool },
    Update { table: String, alias: Option<String>, set: Vec<Assign>, from: Vec<From>, filter: Option<Expr>, returning: Vec<Item>, with: Vec<Cte> },
    Delete { table: String, alias: Option<String>, using: Vec<From>, filter: Option<Expr>, returning: Vec<Item>, with: Vec<Cte> },
    /// (matched, extra condition, action)
    Merge { table: String, alias: Option<String>, using: From, on: Expr, whens: Vec<(bool, Option<Expr>, MergeAct)> },
    Truncate(String),
    Begin, Commit, Rollback(Option<String>), Savepoint(String), Release(String),
}
