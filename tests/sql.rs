use slopsql::{check_script, host::check_program, lex::Host, parse_as, Context, Dialect};

fn errs(sql: &str) -> Vec<slopsql::Error> { check_script(sql, Dialect::Ansi).1 }
#[track_caller]
fn good(sql: &str) { let e = errs(sql); assert!(e.is_empty(), "{sql}\n{e:#?}") }
#[track_caller]
fn syntax(sql: &str) { let e = errs(sql); assert!(!e.is_empty() && !e[0].rule, "should be a syntax error: {sql}\n{e:?}") }
#[track_caller]
fn rule(sql: &str, has: &str) {
    let e = errs(sql);
    assert!(e.iter().any(|e| e.rule && e.message.contains(has)), "want rule error containing {has:?}: {sql}\n{e:?}")
}

#[test]
fn standard_sql() {
    for q in [
        "SELECT DISTINCT a, t.*, COUNT(*) FILTER (WHERE x > 1) AS n FROM s.t AS t LEFT OUTER JOIN u USING (id) GROUP BY ROLLUP (a, b) HAVING COUNT(*) > 1 ORDER BY 2 + a DESC NULLS LAST OFFSET 5 ROWS FETCH NEXT 10 ROWS WITH TIES;",
        "WITH RECURSIVE r (n) AS (VALUES (1) UNION ALL SELECT n + 1 FROM r WHERE n < 10) SELECT * FROM r;",
        "SELECT a, RANK() OVER (PARTITION BY b ORDER BY c ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW EXCLUDE TIES) FROM t;",
        "SELECT * FROM t MATCH_RECOGNIZE (PARTITION BY s ORDER BY d MEASURES A.p AS sp ONE ROW PER MATCH AFTER MATCH SKIP PAST LAST ROW PATTERN (A B+ C{2,3}?) DEFINE B AS B.p < PREV(B.p));",
        "MERGE INTO t USING s ON t.id = s.id WHEN MATCHED AND s.x IS NULL THEN DELETE WHEN MATCHED THEN UPDATE SET x = s.x WHEN NOT MATCHED THEN INSERT (id, x) VALUES (s.id, s.x);",
        "CREATE TABLE p (id INTEGER GENERATED ALWAYS AS IDENTITY PRIMARY KEY, s TIMESTAMP(6) GENERATED ALWAYS AS ROW START, e TIMESTAMP(6) GENERATED ALWAYS AS ROW END, PERIOD FOR SYSTEM_TIME (s, e)) WITH SYSTEM VERSIONING;",
        "SELECT * FROM p FOR SYSTEM_TIME AS OF TIMESTAMP '2024-01-01 00:00:00' WHERE id = 1;",
        "SELECT 0xFF, 0o17, 0b1010, 1_000_000, 1.5E-3, .5, 1. FROM t;",
        "SELECT GREATEST(a, b), LEAST(a, b), ANY_VALUE(c), LPAD(d, 5), RTRIM(d, 'x') FROM t;",
        "CREATE TABLE j (doc JSON);",
        "SELECT JSON_OBJECT('a' VALUE 1 ABSENT ON NULL RETURNING VARCHAR(100)), JSON_EXISTS(doc, 'lax $.a?(@ > 1 && @ <= 5)') FROM j;",
        "SELECT doc.items[0].price.number() FROM j;",
        "SELECT * FROM JSON_TABLE(x.d, 'strict $.a[*]' COLUMNS (i FOR ORDINALITY, n INTEGER PATH 'lax $.n' NULL ON EMPTY, NESTED PATH 'lax $.k[*]' COLUMNS (k CHAR(3)))) AS jt;",
        "SELECT CAST(d AS DATE FORMAT 'YYYY-MM-DD') FROM t;",
        "SELECT 'it''s' , U&'d\\0061t\\+000061', U&'!0061' UESCAPE '!', N'x', X'0A ff', _UTF8'abc' FROM t;",
        "SELECT 'a'\n  'b' FROM t; /* outer /* nested */ still */",
        "SELECT \"select\" FROM \"Weird \"\"name\"\"\";",
        "SELECT größe FROM straße;",
        "SELECT a<-1 FROM t;",
        "START TRANSACTION ISOLATION LEVEL SERIALIZABLE, READ ONLY; COMMIT WORK AND NO CHAIN;",
        "GRANT SELECT (a, b), UPDATE ON TABLE t TO PUBLIC, r WITH GRANT OPTION;",
        "VALUES (1, 'a'), (2, 'b'); TABLE t;",
        "INSERT INTO t (a, b) VALUES (DEFAULT, NULL);",
    ] { good(q) }
}

#[test]
fn other_parts() {
    // Part 4 PSM
    good("CREATE PROCEDURE p (IN n INTEGER, OUT r INTEGER) LANGUAGE SQL MODIFIES SQL DATA
          l: BEGIN ATOMIC
            DECLARE i INTEGER DEFAULT 0;
            DECLARE EXIT HANDLER FOR SQLSTATE '22012' SET r = 0;
            w: WHILE i < n DO SET i = i + 1; IF i = 5 THEN LEAVE w; ELSEIF i = 7 THEN ITERATE w; END IF; END WHILE w;
            SET r = i;
          END l;");
    // Part 9 MED
    good("CREATE SERVER s FOREIGN DATA WRAPPER w OPTIONS (host 'h', user 'u'); CREATE FOREIGN TABLE f (a INTEGER) SERVER s; CREATE TABLE d (l DATALINK);");
    // Part 13 JRT
    good("CREATE FUNCTION f (a INTEGER) RETURNS INTEGER LANGUAGE JAVA NO SQL EXTERNAL NAME 'jar:Cls.m' PARAMETER STYLE JAVA;");
    // Part 14 XML
    good("SELECT XMLELEMENT(NAME \"e\", XMLATTRIBUTES(a AS \"x\"), b), XMLQUERY('$d/a' PASSING BY REF doc AS \"d\" RETURNING CONTENT NULL ON EMPTY) FROM t WHERE doc IS DOCUMENT;");
    // Part 15 MDA
    good("CREATE TABLE m (a INTEGER MDARRAY [x (0:9), y (0:9)]);");
    good("SELECT MDARRAY [x (0:1)] [1, 2], a[x (3), y (0:5)] FROM m;");
    // Part 16 PGQ
    good("SELECT * FROM GRAPH_TABLE (g MATCH (a IS person WHERE a.age > 30)-[e IS knows]->{1,3}(b) COLUMNS (a.name AS n, COUNT(e.id) AS c)) AS gt;");
    good("CREATE PROPERTY GRAPH g VERTEX TABLES (person KEY (id) LABEL person PROPERTIES (id, name)) EDGE TABLES (knows KEY (id) SOURCE KEY (a) REFERENCES person (id) DESTINATION KEY (b) REFERENCES person (id));");
    // Part 3 CLI, Part 9 wrapper interface
    parse_as("SQLAllocHandle (HandleType IN SMALLINT, OutputHandle OUT INTEGER) RETURNS SMALLINT", "CLI routine", Context::Any).map(|_| ()).unwrap();
}

#[test]
fn vendor_extensions_are_rejected() {
    for q in [
        "SELECT 1;", "SELECT * FROM t LIMIT 5;", "SELECT * FROM t OFFSET 5;", "SELECT TOP 5 * FROM t;",
        "SELECT a::INTEGER FROM t;", "SELECT * FROM t WHERE a ILIKE 'x';", "SELECT `a` FROM t;", "SELECT [a] FROM t;",
        "SELECT * FROM t WHERE a != 1;", "SELECT * FROM t WHERE a == 1;", "SELECT a % 2 FROM t;",
        "CREATE TABLE t (a TEXT NOT NULL AUTO_INCREMENT);", "CREATE TABLE t (id SERIAL, b NOT NULL NULL);",
        "CREATE TABLE IF NOT EXISTS t (a INTEGER);", "DROP TABLE t;", "DROP TABLE IF EXISTS t CASCADE;",
        "CREATE INDEX i ON t (a);", "INSERT INTO t VALUES (1) ON CONFLICT DO NOTHING;", "INSERT INTO t VALUES (1) RETURNING a;",
        "REPLACE INTO t VALUES (1);", "SELECT * FROM (SELECT a FROM t);", "SELECT NULL FROM t;", "BEGIN;",
        "SELECT a FROM t WHERE b = ?;", "SELECT a FROM t WHERE b = :x;", "SELECT _x FROM t;", "SELECT user_id FROM order;",
        "SELECT * FROM t # comment\n;", "SELECT 1FROM t;", "SELECT a FROM t", "UPDATE t SET a = 1 FROM u;", "SELECT 'a' 'b' FROM t;",
        "SELECT IFNULL(a, 1) b c FROM t;", "SELECT 0x FROM t;", "SELECT 1__0 FROM t;", "SELECT X'ABC' FROM t;", "SELECT \"\" FROM t;",
        "SELECT 'open FROM t;", "SELECT a /* open FROM t;",
    ] { syntax(q) }
}

#[test]
fn syntax_rules() {
    rule("CREATE TABLE t (a INTEGER, A INTEGER);", "duplicate column");
    good("CREATE TABLE t (a INTEGER, \"a\" INTEGER);");
    rule("CREATE TABLE t (a INTEGER, \"A\" INTEGER);", "duplicate column");
    rule("CREATE TABLE t (a INTEGER, U&\"\\0041\" INTEGER);", "duplicate column");
    rule("CREATE TABLE t (a INTEGER PRIMARY KEY, b INTEGER PRIMARY KEY);", "one PRIMARY KEY");
    rule("CREATE TABLE t (a INTEGER, FOREIGN KEY (a) REFERENCES u (b, c));", "references 2");
    rule("CREATE TABLE t (a DECIMAL(5, 6));", "scale");
    let edge = |k: &str| format!("CREATE PROPERTY GRAPH g VERTEX TABLES (v) EDGE TABLES (e KEY (id) SOURCE KEY (a, b) REFERENCES v (x, y) DESTINATION KEY (c, d) REFERENCES v {k});");
    good(&edge("(x, y)"));
    good(&edge(""));
    rule(&edge("(x)"), "edge key has 2 columns");
    rule("CREATE TABLE t (a CHAR(0));", "greater than 0");
    rule("INSERT INTO t (a, b) VALUES (1);", "names 2 columns");
    rule("INSERT INTO t (a, a) VALUES (1, 2);", "duplicate");
    rule("VALUES (1, 2), (3);", "differ in length");
    rule("SELECT a, b FROM t UNION SELECT a FROM u;", "2 and 1");
    good("SELECT * FROM t UNION SELECT a FROM u;");
    good("SELECT a, b FROM t UNION CORRESPONDING SELECT a FROM u;");
    rule("SELECT 1 + (SELECT a, b FROM t) FROM t;", "scalar subquery");
    good("SELECT a FROM t WHERE (a, b) = (SELECT c, d FROM u);");
    good("UPDATE t SET (a, b) = (SELECT c, d FROM u);");
    rule("SELECT a FROM t WHERE COUNT(*) > 1;", "not allowed in <where clause>");
    good("SELECT a FROM t WHERE a > (SELECT MAX(b) FROM u);");
    rule("SELECT SUM(COUNT(*)) FROM t;", "nested");
    good("SELECT SUM(SUM(a)) OVER (ORDER BY b) FROM t GROUP BY b;");
    good("SELECT a FROM t GROUP BY a HAVING EXISTS (SELECT * FROM u WHERE SUM(t.b) = u.b);");
    good("WITH g (a, b) AS (SELECT t.* FROM t) SELECT * FROM g;");
    rule("SELECT a FROM t WHERE RANK() OVER (ORDER BY a) = 1;", "window function");
    rule("UPDATE t SET a = 1, a = 2;", "duplicate SET");
    rule("WITH x AS (TABLE a), x AS (TABLE b) SELECT * FROM x;", "WITH query name");
    rule("CREATE VIEW v (a, b) AS SELECT a FROM t;", "2 column names for 1");
    rule("SELECT DATE '2023-02-29' FROM t;", "valid date");
    good("SELECT DATE '2024-02-29' FROM t;");
    rule("SELECT TIME '25:00:00' FROM t;", "valid time");
    rule("SELECT INTERVAL '1' YEAR TO MONTH FROM t;", "does not match");
    rule("SELECT INTERVAL '1' DAY TO MONTH FROM t;", "invalid <interval qualifier>");
    good("SELECT INTERVAL '1 10:20:30.5' DAY(3) TO SECOND(2) FROM t;");
    rule("SELECT JSON_VALUE(d, '$.a') FROM t;", "JSON path");
    rule("SELECT JSON_VALUE(d, 'lax $.a[') FROM t;", "JSON path");
    rule("SELECT CAST(d AS DATE FORMAT 'YYYY-QQ') FROM t;", "datetime template");
    rule("SELECT U&'\\00' FROM t;", "Unicode escape");
    rule("SELECT U&'x' UESCAPE '+' FROM t;", "UESCAPE");
    rule(&format!("SELECT {} FROM t;", "a".repeat(129)), "128");
    rule("CREATE PROCEDURE p () a: BEGIN DECLARE x INTEGER; END b;", "ending label");
    rule("CREATE PROCEDURE p () SIGNAL SQLSTATE '00000';", "class 00");
}

#[test]
fn contexts() {
    let ok = |s, c: Context| parse_as(s, c.start(), c).is_ok();
    assert!(ok("SELECT a FROM t WHERE b = ?", Context::Prepared));
    assert!(!ok("SELECT a FROM t WHERE b = :x", Context::Prepared));
    assert!(ok("MODULE m LANGUAGE C AUTHORIZATION u PROCEDURE p (SQLSTATE, :a INTEGER); DELETE FROM t WHERE x = :a;", Context::Module));
}

#[test]
fn host_programs() {
    let run = |s, h| { let (n, e) = check_program(s, h); (n, e.len()) };
    let c = "/* EXEC SQL bogus; */\nEXEC SQL BEGIN DECLARE SECTION;\n long id; char nm[20];\nEXEC SQL END DECLARE SECTION;\nint main() { puts(\"EXEC SQL no\"); EXEC SQL SELECT n INTO :nm FROM t WHERE i = :id; EXEC SQL WHENEVER NOT FOUND GOTO done; EXEC SQL COMMIT; }";
    let (n, e) = check_program(c, Host::C);
    assert!(e.is_empty() && n == 4, "{n} {e:?}");
    assert_eq!(run("int f() { EXEC SQL SELEC 1; EXEC SQL COMMIT; }", Host::C), (1, 1));
    assert_eq!(run("       EXEC SQL FETCH c INTO :WS-ID END-EXEC.", Host::Cobol), (1, 0));
    let j = "class A { void f() throws Exception { #sql { DELETE FROM t WHERE id = :x }; #sql [ctx] { INSERT INTO t VALUES (:(a.b())) }; } }";
    let (n, e) = check_program(j, Host::Java);
    assert!(e.is_empty() && n == 2, "{n} {e:?}");
}

/// ISO's own schema scripts. The rejected statements are defects in the published files
/// (unbalanced parentheses, missing correlation names, placeholders such as `L`, a view with
/// 67 column names over 66 columns); see README.
#[test]
fn iso_schema_scripts() {
    for (f, n, bad) in [
        ("11(E)_Schemata", 316, vec![72, 336, 671, 3500, 3509, 6161]), ("13(E)_JRT", 12, vec![]), ("14(E)_XML", 21, vec![547, 554]),
        ("15(E)_MDA", 2, vec![90]), ("16(E)_PGQ", 44, vec![35, 492]), ("4(E)_PSM", 14, vec![42]), ("9(E)_MED", 57, vec![652]),
    ] {
        let s = std::fs::read_to_string(format!("{}/iso/ISO_IEC_9075-{f}-schema-definition.sql", env!("CARGO_MANIFEST_DIR"))).unwrap();
        let (st, e) = check_script(&s, Dialect::Ansi);
        let lines: Vec<usize> = e.iter().map(|e| slopsql::line_col(&s, e.pos).0).collect();
        assert_eq!((st.len(), lines), (n, bad), "{f}");
    }
}

/// Ambiguous text gets the plain reading.
#[test]
fn tree_preferences() {
    let s = "SELECT a.b, (SELECT c FROM t) FROM t;";
    let d = check_script(s, Dialect::Ansi).0[0].tree.dump(s, true);
    assert!(d.contains("<column reference>") && d.contains("<scalar subquery>"), "{d}");
    assert!(!d.contains("JSON") && !d.contains("<row subquery>"), "{d}");
}

fn slop(sql: &str) -> Vec<slopsql::Error> { check_script(sql, Dialect::Slop).1 }

#[test]
fn postgres_syntax() {
    for q in [
        "SELECT 1", "SELECT a::int, b->>'k', arr[1:2] FROM t WHERE a != 3 AND b ~* 'x' LIMIT 5 OFFSET 2;",
        "SELECT DISTINCT ON (a) a, value, date FROM t ORDER BY a, b DESC;", "SELECT * FROM (SELECT 1);",
        "INSERT INTO t (a) VALUES (1) ON CONFLICT (a) DO UPDATE SET a = excluded.a RETURNING *;",
        "CREATE TABLE IF NOT EXISTS t (id bigserial PRIMARY KEY, tags text[] DEFAULT '{}', j jsonb);",
        "CREATE UNIQUE INDEX CONCURRENTLY i ON t USING gin (lower(a)) WHERE b IS NOT NULL;",
        "BEGIN; SAVEPOINT s; DROP TABLE IF EXISTS t; COMMIT;", "COPY t FROM STDIN WITH (FORMAT csv);",
        "CREATE FUNCTION f(a int) RETURNS int LANGUAGE plpgsql AS $body$ BEGIN RETURN a; END; $body$;",
        "CREATE FUNCTION f() RETURNS int BEGIN ATOMIC SELECT 1; SELECT 2; END;",
        "DO $$ BEGIN PERFORM 1; END $$; VACUUM ANALYZE t; EXPLAIN (ANALYZE) SELECT 1;",
        "SELECT E'a\\n', $1, 5 !@#-- comment\n b\n FROM t;", "SELECT INTERVAL '1 day 2 hours', TIMESTAMPTZ 'now';",
        "\\d t\nSELECT 1;\n\\set x 1\n",
        // ANSI that PostgreSQL cannot parse stays valid, in the same script
        "SELECT 1; SELECT * FROM t MATCH_RECOGNIZE (PATTERN (A+) DEFINE A AS A.x > 1); SELECT 2;",
    ] { let e = slop(q); assert!(e.is_empty(), "{q}\n{e:?}") }
    for q in ["SELECT a FROM t WHERE;", "SELEC 1;", "SELECT 1 +;", "SELECT 'open;", "SELECT $$open;", "SELECT 1a;", "SELECT a FROM t LIMIT 5 5;", "SELECT a < b < c;"] {
        assert!(!slop(q).is_empty(), "{q}");
    }
    // structural rules hold in both
    assert!(!slop("CREATE TABLE t (a INTEGER, a INTEGER);").is_empty());
}

/// Both syntaxes inside one statement.
#[test]
fn mixed_syntax() {
    for q in [
        "SELECT * FROM t MATCH_RECOGNIZE (PATTERN (A+) DEFINE A AS A.x > 1) AS m WHERE m.id != 3 ORDER BY id LIMIT 5;",
        "SELECT a::int, d.items[0].price FROM j AS d OFFSET 2 LIMIT 5;",
        "SELECT TRIM(BOTH 'x' FROM a) COLLATE c, b::text FROM t FOR SYSTEM_TIME AS OF TIMESTAMP '2024-01-01 00:00:00' WHERE b ILIKE '%x%';",
        "INSERT INTO t (a) SELECT x FROM u FOR SYSTEM_TIME AS OF CURRENT_TIMESTAMP ON CONFLICT (a) DO NOTHING RETURNING a;",
        "SELECT LISTAGG(a, ',' ON OVERFLOW TRUNCATE WITH COUNT) WITHIN GROUP (ORDER BY a), value % 2 FROM t GROUP BY 2 LIMIT 1;",
        "CREATE TABLE IF NOT EXISTS t (id serial PRIMARY KEY, tags text MULTISET, date date DEFAULT now() NOT NULL);",
        "SELECT E'a\\n' || $$b$$ FROM t WHERE x MEMBER OF y LIMIT ALL;",
        "SELECT * FROM (SELECT 1 AS n) WHERE (n) IS NOT NULL AND n SUBMULTISET OF n;",
    ] { let e = slop(q); assert!(e.is_empty(), "{q}\n{e:?}"); assert!(!errs(q).is_empty(), "already ANSI: {q}") }
    for q in [
        "SELECT * FROM t MATCH_RECOGNIZE (PATTERN (A+) DEFINE A AS A.x > 1) LIMIT 5 5;", "SELECT a FROM t FOR SYSTEM_TIME AS OF LIMIT 5 5;",
        "SELECT a MEMBER OF b !! c FROM t;",
    ] { assert!(!slop(q).is_empty(), "{q}") }
}
