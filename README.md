# slopsql

A SQL dialect: all of SQL:2023 (ISO/IEC 9075:2023, every part), plus PostgreSQL syntax.

Written in Rust with no dependencies. It does four things:

- **validates** SQL and gives you a syntax tree (all of the dialect);
- **checks names and types** against your tables (most of it);
- **runs** SQL (the everyday part, listed below), in memory or saved to a file;
- **reads and writes SQLite databases** in place, with SQLite's own SQL.

Neither grammar was retyped by hand. The ANSI side runs ISO's own published BNF, and the
PostgreSQL side is generated from PostgreSQL 18's `gram.y`.

## Build

```sh
./fetch-iso.sh        # ISO's grammar files; free, but not redistributable
cargo build --release
```

## Use

```sh
slopsql check file.sql                 # SQL:2023 + PostgreSQL syntax
slopsql check --strict file.sql        # SQL:2023 and nothing else
slopsql check --catalog file.sql       # also check names and types against the file's own tables
slopsql run file.sql                   # execute; with no file, a prompt
slopsql run --db my.db file.sql        # the same, keeping the data in my.db
slopsql run --db app.sqlite file.sql   # an existing SQLite file: SQLite's SQL, same file
slopsql run --sqlite --db new.db f.sql # makes a SQLite file
slopsql tree file.sql                  # syntax tree (--full for every production)
slopsql check --as prepared q.sql      # allows ? parameters
slopsql check --as module m.sql        # SQL-client modules
slopsql check --as c prog.c            # EXEC SQL in ada, c, cobol, fortran, mumps, pascal, pli
slopsql check --as java A.java         # SQLJ
slopsql check --as '<query expression>' q.sql   # any ISO nonterminal
```

```rust
let (statements, errors) = slopsql::check_script(sql, slopsql::Dialect::Slop);

let mut db = slopsql::engine::Engine::new();   // or Engine::open("my.db")?
let results = db.execute("CREATE TABLE t (a INTEGER); INSERT INTO t VALUES (1); TABLE t;")?;

let mut db = slopsql::lite::Conn::open("app.sqlite")?;   // a SQLite file, SQLite's SQL
let mut find = db.prepare("SELECT name FROM users WHERE id = ?")?;
let answer = db.run_prepared(&mut find, &[slopsql::sqlite::Cell::Int(7)])?;
```

## The engine

Works in memory, with no network server or concurrency.

**Indexes:** primary keys, `UNIQUE` and `CREATE INDEX` are used for `=`, `IN`, `<`, `>`, `BETWEEN`,
joins, correlated subqueries, foreign keys, `UPDATE` and `DELETE`, when they look cheaper than
reading the table. They also serve `ORDER BY` with a `LIMIT` on one table, and `MIN` and `MAX` of a
whole table. They are not used for `LIKE`, `OR` or `CHAR(n)` columns. An index on an expression is accepted but does
nothing.

**Join order:** inner joins run in whatever order looks cheapest, judged from index counts and small
samples, so there is nothing like `ANALYZE` to run (`src/engine/join.rs`). Outer and `LATERAL`
joins stay where they are written, and no other join moves across them.

**Saving:** with `--db FILE` the database lives in one file, and each commit is flushed to disk
before its result is shown. Outside a transaction every statement is its own commit, so wrap bulk
loads in `BEGIN` and `COMMIT`. After a crash, the next open drops a commit that was only partly
written and says so. Damage before the last commit is refused, not guessed at. Damage to the last
commit itself looks the same as an unfinished write, so it is dropped too. One process can have
the file open at a time, the data must fit in memory, and old row versions are cleaned out when
the file is opened. The layout is described in `src/engine/store.rs`.

**Runs:** `SELECT` with every kind of join, `LATERAL`, grouping sets, window functions, set
operations, correlated subqueries and recursive `WITH`; `INSERT` (with `ON CONFLICT`), `UPDATE`,
`DELETE`, `MERGE` and `RETURNING`; tables, views, `ALTER TABLE`; primary, unique, foreign key,
check and not-null constraints with cascades; identity and generated columns; transactions and
savepoints. Types: integers, `NUMERIC` (38 digits), `REAL`, `DOUBLE PRECISION`, character types,
`BOOLEAN`, `DATE`, `TIME`, `TIMESTAMP`, `INTERVAL`.

**Does not run yet:** functions, procedures and triggers, JSON, XML, arrays, time zones,
`MATCH_RECOGNIZE`, graph queries, system-versioned tables, regular expressions. These parse, and
the engine answers `0A000 not supported` rather than guessing.

Where ANSI and PostgreSQL disagree on meaning, ANSI wins: unquoted names fold to upper case,
`1e3` is approximate, uniqueness is checked when the statement ends (so `SET id = id + 1` works),
`GREATEST` with a NULL is NULL, `LIKE` has no escape character unless you give one, and a failed
statement does not abort its transaction.

### Compared with SQLite

Same SQL text, same data (10,000 customers, 200,000 orders), one thread, in memory unless noted,
answers checked to be equal. Measured on a 2.8 GHz Xeon with SQLite 3.55.0 from the `rusqlite`
crate, both built with optimization, slopsql also with link-time optimization. Times under a
microsecond or so vary by a tenth from run to run, and those with a disk by more.

|  | slopsql | SQLite | ratio | fresh parse |
|---|--:|--:|--:|--:|
| insert 10000 rows, one statement | 4.77 ms | 4.15 ms | 1.1x slower | 828.1 us |
| insert 200000 rows, one statement | 126.89 ms | 154.17 ms | 1.2x faster | 1.26 ms |
| create an index | 16.50 ms | 56.75 ms | 3.4x faster | 119.9 us |
| create a second index | 17.66 ms | 64.99 ms | 3.7x faster | 146.3 us |
| count rows | 0.5 us | 11.5 us | 25.4x faster | 89.2 us |
| filter without an index, then sum | 3.03 ms | 6.84 ms | 2.3x faster | 332.8 us |
| text search (LIKE) | 7.47 ms | 12.26 ms | 1.6x faster | 178.8 us |
| range on an index (1%) | 73.4 us | 111.7 us | 1.5x faster | 365.3 us |
| group by | 8.90 ms | 19.84 ms | 2.2x faster | 434.8 us |
| join everything, then group | 18.72 ms | 95.13 ms | 5.1x faster | 715.6 us |
| join through an index | 143.2 us | 325.0 us | 2.3x faster | 680.5 us |
| correlated EXISTS | 18.80 ms | 83.81 ms | 4.5x faster | 557.2 us |
| top 10 without an index | 4.26 ms | 12.62 ms | 3.0x faster | 311.3 us |
| top 10 from an index | 3.2 us | 5.9 us | 1.9x faster | 371.0 us |
| highest value from an index | 0.9 us | 2.8 us | 3.0x faster | 148.3 us |
| window function | 89.96 ms | 243.41 ms | 2.7x faster | 621.7 us |
| sort everything | 195.77 ms | 361.07 ms | 1.8x faster | 534.7 us |
| copy a table | 28.20 ms | 34.07 ms | 1.2x faster | 108.9 us |
| update every row | 13.03 ms | 28.12 ms | 2.2x faster | 117.6 us |
| delete half the rows | 16.09 ms | 19.13 ms | 1.2x faster | 174.4 us |
| select by primary key, each | 1.5 us | 4.3 us | 2.9x faster | 124.5 us |
| select by index, each | 6.7 us | 15.1 us | 2.3x faster | 203.2 us |
| insert, each | 3.7 us | 5.9 us | 1.6x faster | 225.3 us |
| update by key, each | 2.9 us | 6.4 us | 2.2x faster | 167.3 us |
| delete by key, each | 2.7 us | 4.2 us | 1.6x faster | 102.5 us |
| prepared: select by primary key, each | 1.3 us | 1.3 us | 1.0x slower |  |
| prepared: select by index, each | 7.4 us | 11.0 us | 1.5x faster |  |
| prepared: insert, each | 2.5 us | 3.0 us | 1.2x faster |  |
| prepared: update by key, each | 2.5 us | 2.8 us | 1.1x faster |  |
| prepared: delete by key, each | 2.8 us | 2.5 us | 1.1x slower |  |
| insert and commit to disk, each (SQLite WAL) | 106.5 us | 145.3 us | 1.4x faster |  |
| insert and commit to disk, each (SQLite DELETE) | 106.5 us | 495.1 us | 4.6x faster |  |

"Fresh parse" is what a statement costs extra the first time. The parser interprets ISO's grammar
directly, which takes 0.2 to 1 ms, so parses are reused: statements that differ only in numbers,
strings and spacing share one (`src/cache.rs`). The slopsql column shows that case; text that is
different every time pays the full price. Dates and times cost about 30 us more, because what they
say is checked by the grammar. Statements with comments, `$` or prefixed strings are not cached.
Disk timings vary a lot between runs.

Joins with their tables written in every possible order (100,000 items, 20,000 orders, 2,000
customers):

| join | slopsql best order | slopsql worst order | SQLite best | SQLite worst |
|---|--:|--:|--:|--:|
| one customer's items, 4 tables | 0.03 ms | 0.04 ms | 0.03 ms | 0.05 ms |
| one customer by name, 3 tables | 0.05 ms | 0.07 ms | 33.57 ms | 34.20 ms |
| one region, one product, 5 tables | 0.10 ms | 0.13 ms | 31.94 ms | 32.66 ms |
| everything, 3 tables | 14.05 ms | 15.67 ms | 40.46 ms | 40.93 ms |

To repeat it: `cd tools/bench && cargo run --release`, and the same with `--bin joins`.
`tools/compare_joins.py` checks random joins against PostgreSQL, and `tools/compare_writes.py` random
writes, many of them failing. `tools/compare_builds.py` checks that
queries give the same rows with and without indexes.

## SQLite files

`slopsql::lite` opens a SQLite database file, reads and writes it in place, and follows SQLite's
rules instead of ANSI's: its types, its comparisons, its errors. Nothing is converted. SQLite can
open the file before, after and between, and while slopsql has it open: both use the same locks and
the same rollback journal. No SQLite code is in it; the bundled SQLite is only in `tools/`, to compare with.

**What is there:** tables with and without row ids, `STRICT`, generated columns, every kind of index,
views, triggers, foreign keys, upserts, `RETURNING`, all joins, window functions, recursive `WITH`,
JSON, dates, `ALTER TABLE`, `VACUUM`, `ATTACH`, savepoints, most `PRAGMA`s.

**What is not:**

- virtual tables, so no FTS5 or R-tree, and no extensions or functions of your own;
- writing UTF-16 databases, and encrypted ones;
- WAL mode together with other open connections: a file in WAL mode works when slopsql has it alone;
- a commit to several attached files at once is not atomic if the machine stops in the middle;
- indexes for `LIKE` and `OR` across several indexes. `ANALYZE` fills `sqlite_stat1` for SQLite to use, but
  slopsql's own planner does not read it;
- where SQLite leaves an order open (rows without `ORDER BY`, which row stands for a group), the
  choice can differ;
- `libsqlite3` itself: programs written for SQLite's C functions cannot use this yet.

**Commits** wait for the disk as SQLite's do by default (`PRAGMA synchronous` works). Between commits
a `-journal` file with its header wiped stays beside the database, as with SQLite's `journal_mode=PERSIST`.
It goes away when the database is closed.

### Speed

The same work as above, on a file each and in memory, answers compared and the files checked
with `PRAGMA integrity_check`:

| | slopsql, file | SQLite, file | ratio | slopsql, memory | SQLite, memory | ratio |
|---|--:|--:|--:|--:|--:|--:|
| insert 10000 rows, one statement | 4.17 ms | 5.32 ms | 1.3x faster | 3.20 ms | 4.23 ms | 1.3x faster |
| insert 200000 rows, one statement | 107.65 ms | 183.37 ms | 1.7x faster | 97.29 ms | 156.67 ms | 1.6x faster |
| create an index | 42.30 ms | 63.18 ms | 1.5x faster | 39.95 ms | 55.35 ms | 1.4x faster |
| create a second index | 47.07 ms | 72.33 ms | 1.5x faster | 41.63 ms | 64.28 ms | 1.5x faster |
| count rows | 12.2 us | 345.7 us | 28.4x faster | 8.3 us | 11.6 us | 1.4x faster |
| filter without an index, then sum | 2.21 ms | 7.67 ms | 3.5x faster | 2.18 ms | 6.70 ms | 3.1x faster |
| text search (LIKE) | 5.52 ms | 13.89 ms | 2.5x faster | 5.46 ms | 12.42 ms | 2.3x faster |
| range on an index (1%) | 40.5 us | 114.9 us | 2.8x faster | 37.6 us | 110.8 us | 2.9x faster |
| group by | 7.67 ms | 20.61 ms | 2.7x faster | 7.58 ms | 19.57 ms | 2.6x faster |
| join everything, then group | 59.01 ms | 100.69 ms | 1.7x faster | 58.57 ms | 94.93 ms | 1.6x faster |
| join through an index | 123.5 us | 244.5 us | 2.0x faster | 108.9 us | 220.7 us | 2.0x faster |
| correlated EXISTS | 49.24 ms | 178.75 ms | 3.6x faster | 43.73 ms | 79.94 ms | 1.8x faster |
| top 10 without an index | 2.16 ms | 13.56 ms | 6.3x faster | 2.08 ms | 12.53 ms | 6.0x faster |
| top 10 from an index | 5.8 us | 7.8 us | 1.3x faster | 1.9 us | 5.0 us | 2.6x faster |
| highest value from an index | 4.3 us | 5.4 us | 1.3x faster | 1.2 us | 2.5 us | 2.0x faster |
| window function | 111.06 ms | 359.57 ms | 3.2x faster | 104.67 ms | 235.00 ms | 2.2x faster |
| sort everything | 146.83 ms | 364.13 ms | 2.5x faster | 141.73 ms | 353.16 ms | 2.5x faster |
| copy a table | 22.85 ms | 43.52 ms | 1.9x faster | 14.32 ms | 33.53 ms | 2.3x faster |
| update every row | 25.98 ms | 46.67 ms | 1.8x faster | 10.01 ms | 27.17 ms | 2.7x faster |
| delete half the rows | 21.37 ms | 32.38 ms | 1.5x faster | 8.42 ms | 13.33 ms | 1.6x faster |
| select by primary key, each | 4.7 us | 7.4 us | 1.6x faster | 0.9 us | 3.8 us | 4.0x faster |
| select by index, each | 10.2 us | 16.6 us | 1.6x faster | 6.3 us | 12.3 us | 1.9x faster |
| insert, each | 2.7 us | 9.4 us | 3.5x faster | 3.7 us | 5.5 us | 1.5x faster |
| update by key, each | 2.2 us | 9.4 us | 4.3x faster | 2.8 us | 5.6 us | 2.0x faster |
| delete by key, each | 2.1 us | 7.5 us | 3.6x faster | 2.5 us | 3.8 us | 1.5x faster |
| prepared: select by primary key, each | 0.7 us | 1.3 us | 1.9x faster | 0.7 us | 0.9 us | 1.3x faster |
| prepared: select by index, each | 5.1 us | 8.8 us | 1.7x faster | 5.2 us | 8.1 us | 1.5x faster |
| prepared: insert, each | 2.0 us | 6.7 us | 3.4x faster | 2.1 us | 2.7 us | 1.3x faster |
| prepared: update by key, each | 1.7 us | 4.7 us | 2.7x faster | 1.9 us | 2.1 us | 1.1x faster |
| prepared: delete by key, each | 2.1 us | 5.9 us | 2.7x faster | 2.1 us | 2.2 us | 1.0x faster |
| insert and commit to disk, each | 412.4 us | 577.6 us | 1.4x faster |  |  |  |

"Each" lines send a new text every time. Like the statements above, those that differ only in their
values share a plan (`src/lite/shape.rs`). To repeat it: `cd tools/bench && cargo run --release --bin files`,
with `memory` for the other half.

### How it is checked

All in `tools/interop`, against SQLite 3.55.0:

- `slt`: SQLite's own [logic tests](https://sqlite.org/sqllogictest/). Of a sample of 46,071 statements, 46,070 agree; the other one is two
  statements in one call, which the test expects to be refused.
- `duel`: random databases and queries, every answer, error and table compared. Differences are in about
  one database of 1,000, nearly all about an order that SQLite leaves open.
- `shapes`: statements that share a plan, with awkward values.
- `same`: scripts side by side, comparing rows, names, errors with their extended codes, and counts of changes.
- `interop`: both take turns on the same files, write at the same time, get killed in the middle of
  commits, and read files with random damage.
- `fuzz`: statements with words taken out, added and swapped. In 695,000 of them nothing crashed, and
  slopsql judged 423 (0.06%) otherwise than SQLite: other orders, and odd things like `INDEXED BY` on a view.
- `torture power`: writes since the last sync get lost, reordered or torn. In 8,000 such power cuts no
  file was damaged and no confirmed commit was missing. SQLite in its default mode, in 4,800 under the same
  rules, had 17 damaged files and lost the last commit 941 times. The rules are harsher than most file
  systems: they also let a deleted file come back after a later write has arrived.
- `torture faults`: a read, write, sync or delete fails, once or for good. 2,400 runs, none wrong.
- `torture journals`: damaged journals and WALs. In 4,000, both recovered the same rows or both refused.
- `torture files`: SQL that reads and writes on damaged files, 4,400 of them, without a crash or a hang.
- `deep`: statements nested up to 60,000 deep, on a stack of 512 kB.
- `own`: the same for the ANSI engine and its file format.

`tools/mutate` checks the checks: it puts one mistake at a time into the storage and the SQLite engine, and
sees whether a quick selection of the above notices. In three samples, 1,100 mistakes in all, about 69% were noticed.
Many of the others change only speed or the size of a buffer, but not all, and nobody has gone through each one. SQLite's
own tests cover every branch of its code, so by that measure slopsql is not there yet.

## How a statement is judged

1. It is parsed as SQL:2023. If it parses, the Syntax Rules below are applied.
2. If that fails, it is parsed as PostgreSQL.
3. If that fails too, it is parsed with both at once: ISO's grammar plus the additions in
   [`dialect/slopsql.bnf`](dialect/slopsql.bnf). So `MATCH_RECOGNIZE (...) ... LIMIT 5` works.
4. If nothing fits, you get the error from whichever grammar got furthest.

`dialect/slopsql.bnf` lists every PostgreSQL spelling that can be combined with ANSI in one
statement. Where the same text is legal in both, the ANSI reading wins (`FROM t LIMIT;` is a
table aliased `LIMIT`).

"PostgreSQL syntax" means what its grammar accepts, not what the server supports. Checks the
server makes later, or in C code ("multiple ORDER BY clauses not allowed"), are not made.
Lines starting with a backslash (`\d`, `\set`) are skipped; `:var` and `\gset` are not handled.

## Conformance, and its limits

ISO publishes the grammar for free, but the rules that go with it are in the paid text. What
is covered:

- **Grammar: complete.** Every production of parts 2, 3, 4, 9, 10, 13, 14, 15 and 16. (Parts 1
  and 11 define no grammar.) Lexical rules that the BNF leaves to prose are hand-written.
- **Syntax Rules: partial.** Those that need no catalog and are public knowledge: duplicate
  names, column counts, one primary key, aggregates in `WHERE`, literal ranges, JSON paths,
  datetime templates, PSM labels and so on.
- **2026 corrections: parts 2, 14 and 16 applied.** None of them changes the grammar. What did
  change here: error codes for `LOG`, `ASIN` and `ACOS`, logarithm base 1 as an error, and edge
  keys having to match vertex keys in length. One is deliberately not followed: part 2 now prints
  a correlation formula that squares and then takes the root, which would make every negative
  correlation positive. `CORR` keeps its sign, as in other databases.
- **Not covered:** conformance flagging by feature, and the 2026 corrections to parts 3, 9, 10, 13
  and 15.

It has not been certified by anyone, and no claim of ISO conformance is made.

## Tests

- Every alternative of every ISO production is derived and parsed back (about 8,600).
- ISO's own schema scripts: 466 statements pass. 13 do not, and all 13 are mistakes in the
  published files (missing correlation names, unbalanced parentheses, a view with 67 column
  names over 66 columns). `tests/sql.rs` pins them.
- `tools/compare_pg.py` compares against the real PostgreSQL 18 parser on its regression
  suite (50,861 statements) and 40,000 mutations of it. There are no syntax disagreements.

- `tools/compare_results.py` runs random queries on the engine and on a real PostgreSQL 16 and
  compares every row. Of 48,000 queries (seeds 3, 4, 5 and 9), 47,948 gave identical rows, 26 the
  same values written differently (`-0`, trailing zeros, last float digit), and 26 were ones
  PostgreSQL itself refuses. None gave different values.

## Licence

MIT, except `pg/`, which is from PostgreSQL under the [PostgreSQL Licence](pg/COPYRIGHT).
ISO's files are not included and are covered by ISO's terms.
