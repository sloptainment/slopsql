# slopsql

A SQL dialect: all of SQL:2023 (ISO/IEC 9075:2023, every part), plus PostgreSQL syntax.

Written in Rust with no dependencies. It does three things:

- **validates** SQL and gives you a syntax tree (all of the dialect);
- **checks names and types** against your tables (most of it);
- **runs** SQL (the everyday part, listed below), in memory or saved to a file.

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
```

## The engine

Works in memory, with no network server or concurrency.

**Indexes:** primary keys, `UNIQUE` and `CREATE INDEX` are used for `=`, `IN`, `<`, `>`, `BETWEEN`,
joins, correlated subqueries, foreign keys, `UPDATE` and `DELETE`, when they look cheaper than
reading the table. They also serve `ORDER BY` with a `LIMIT` on one table, and `MIN` and `MAX` of a
whole table. They are not used for `LIKE`, `OR` or `CHAR(n)` columns, and joins run in the order
written. An index on an expression is accepted but does
nothing.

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
answers checked to be equal. Measured on a 2.8 GHz Xeon with SQLite 3.55.0. Both get
plain SQL text every time; SQLite parses it, slopsql usually reuses an earlier parse (see below).

| | slopsql | SQLite | ratio | fresh parse |
|---|--:|--:|--:|--:|
| insert 10000 rows, one statement | 22.57 ms | 4.15 ms | 5.4x slower | 1.17 ms |
| insert 200000 rows, one statement | 836.59 ms | 151.29 ms | 5.5x slower | 1.86 ms |
| create an index | 56.19 ms | 54.89 ms | 1.0x slower | 206.4 us |
| create a second index | 68.46 ms | 63.60 ms | 1.1x slower | 299.6 us |
| count rows | 6.4 us | 11.6 us | 1.8x faster | 160.8 us |
| filter without an index, then sum | 9.06 ms | 6.88 ms | 1.3x slower | 702.6 us |
| text search (LIKE) | 29.44 ms | 12.32 ms | 2.4x slower | 356.5 us |
| range on an index (1%) | 138.2 us | 112.6 us | 1.2x slower | 693.4 us |
| group by | 30.77 ms | 20.27 ms | 1.5x slower | 789.8 us |
| join everything, then group | 116.98 ms | 95.04 ms | 1.2x slower | 1.18 ms |
| join through an index | 283.2 us | 332.4 us | 1.2x faster | 1.12 ms |
| correlated EXISTS | 42.02 ms | 82.52 ms | 2.0x faster | 1000.0 us |
| top 10 without an index | 10.40 ms | 12.66 ms | 1.2x faster | 642.9 us |
| top 10 from an index | 14.4 us | 6.4 us | 2.3x slower | 621.2 us |
| highest value from an index | 7.7 us | 2.8 us | 2.8x slower | 254.4 us |
| window function | 156.03 ms | 240.75 ms | 1.5x faster | 1.13 ms |
| sort everything | 455.32 ms | 361.27 ms | 1.3x slower | 950.7 us |
| select by primary key, each | 12.3 us | 4.0 us | 3.0x slower | 190.5 us |
| select by index, each | 22.1 us | 14.4 us | 1.5x slower | 377.2 us |
| insert, each | 29.6 us | 5.1 us | 5.8x slower | 410.3 us |
| update by key, each | 33.9 us | 5.1 us | 6.7x slower | 333.9 us |
| delete by key, each | 21.8 us | 4.0 us | 5.5x slower | 183.0 us |
| insert and commit to disk, each (SQLite WAL) | 130.5 us | 149.6 us | 1.1x faster |  |
| insert and commit to disk, each (SQLite DELETE) | 130.5 us | 501.8 us | 3.8x faster |  |

"Fresh parse" is what a statement costs extra the first time. The parser interprets ISO's grammar
directly, which takes 0.2 to 1 ms, so parses are reused: statements that differ only in numbers,
strings and spacing share one (`src/cache.rs`). The slopsql column shows that case; text that is
different every time pays the full price. Dates and times cost about 30 us more, because what they
say is checked by the grammar. Statements with comments, `$` or prefixed strings are not cached.
Disk timings vary a lot between runs.

To repeat it: `cd tools/bench && cargo run --release`. `tools/compare_builds.py` checks that
queries give the same rows with and without indexes.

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
