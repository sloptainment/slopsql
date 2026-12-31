# slopsql

A SQL dialect: all of SQL:2023 (ISO/IEC 9075:2023, every part), plus PostgreSQL syntax.

This is the front end only: a parser and validator in Rust with no dependencies. It tells
you whether SQL is valid and gives you a syntax tree. It does not run queries.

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
slopsql tree file.sql                  # syntax tree (--full for every production)
slopsql check --as prepared q.sql      # allows ? parameters
slopsql check --as module m.sql        # SQL-client modules
slopsql check --as c prog.c            # EXEC SQL in ada, c, cobol, fortran, mumps, pascal, pli
slopsql check --as java A.java         # SQLJ
slopsql check --as '<query expression>' q.sql   # any ISO nonterminal
```

```rust
let (statements, errors) = slopsql::check_script(sql, slopsql::Dialect::Slop);
```

## How a statement is judged

1. It is parsed as SQL:2023. If it parses, the Syntax Rules below are applied.
2. If that fails, it is parsed as PostgreSQL.
3. If both fail, you get the error from whichever grammar got further.

So one script can mix `MATCH_RECOGNIZE` and `ON CONFLICT`, but one statement cannot: each
statement has to be wholly valid in one of the two. Where the same text is legal in both,
the ANSI reading wins (`FROM t LIMIT;` is a table aliased `LIMIT`).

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
- **Not covered:** anything needing table or type definitions, conformance flagging by feature,
  and the 2026 corrigenda (ISO has not updated the grammar files for them).

It has not been certified by anyone, and no claim of ISO conformance is made.

## Tests

- Every alternative of every ISO production is derived and parsed back (about 8,600).
- ISO's own schema scripts: 466 statements pass. 13 do not, and all 13 are mistakes in the
  published files (missing correlation names, unbalanced parentheses, a view with 67 column
  names over 66 columns). `tests/sql.rs` pins them.
- `tools/compare_pg.py` compares against the real PostgreSQL 18 parser on its regression
  suite (50,861 statements) and 40,000 mutations of it. There are no syntax disagreements.

Known slow case: one expression with thousands of `AND`s is quadratic (2,000 takes about 25 s),
because Part 15's grammar for arrays is ambiguous there.

## Licence

MIT, except `pg/`, which is from PostgreSQL under the [PostgreSQL Licence](pg/COPYRIGHT).
ISO's files are not included and are covered by ISO's terms.
