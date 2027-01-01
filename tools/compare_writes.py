"""Random INSERT, UPDATE, DELETE and MERGE statements, many of which fail, on two builds of
slopsql or on PostgreSQL and slopsql. The whole database is compared after each.

  cargo build --release --example engine
  python3 tools/compare_writes.py OLD_ENGINE NEW_ENGINE [statements] [seed]
  python3 tools/compare_writes.py 'host=/tmp port=5499 user=postgres' NEW_ENGINE [statements] [seed]
"""
import collections, random, subprocess, sys
N = int(sys.argv[3]) if len(sys.argv) > 3 else 2000
R = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
PG = '=' in sys.argv[1]
SETUP = ['CREATE TABLE p (id INTEGER PRIMARY KEY, a INTEGER, b INTEGER NOT NULL, s VARCHAR(9) DEFAULT \'dd\', UNIQUE (a, s), CHECK (b < 900))',
    'CREATE TABLE c (id INTEGER PRIMARY KEY, p INTEGER REFERENCES p ON DELETE CASCADE ON UPDATE CASCADE, up INTEGER REFERENCES c ON DELETE SET NULL, v INTEGER UNIQUE)',
    'CREATE TABLE g (id INTEGER PRIMARY KEY, c INTEGER REFERENCES c ON DELETE CASCADE, n INTEGER CHECK (n <> 13))',
    'CREATE TABLE src (i INTEGER, j INTEGER)', 'INSERT INTO src SELECT i, i * 7 % 50 FROM GENERATE_SERIES(1, 400) AS t (i)',
    'CREATE INDEX c_p ON c (p)', 'CREATE INDEX c_up ON c (up, v)', 'CREATE INDEX p_b ON p (b)', 'CREATE INDEX g_c ON g (c)']
def stmt():
    a, b, k, n = R.randrange(60), R.randrange(400), R.randrange(12), R.choice([1, 3, 20, 40, 120])
    return R.choice([
        lambda: "INSERT INTO p VALUES (%d, %d, %d, 's%d')" % (b, k, b, k),
        lambda: "INSERT INTO p SELECT i + %d, j, i, 's' || (i %% 9) FROM src WHERE i <= %d" % (R.choice([0, a, b, 1000 + b]), n),
        lambda: "INSERT INTO p (id, b) SELECT i + %d, i * %d FROM src WHERE i <= %d" % (b, R.choice([1, 1, 9]), n),
        lambda: "INSERT INTO p VALUES (%d, 1, 1, 'x'), (%d, 2, 2, 'x'), (%d, 3, %s, 'x')" % (b, b + 1, R.choice([b, b + 2]), R.choice(['NULL', '5', '950'])),
        lambda: "INSERT INTO c SELECT i + %d, %s, NULL, i + %d FROM src WHERE i <= %d" % (b, R.choice(['i', 'NULL', '(SELECT MIN(id) FROM p)', '(SELECT MAX(id) FROM p)']), R.randrange(500), n),
        lambda: "INSERT INTO c SELECT id + 500, p, id, v + 500 FROM c WHERE id < %d" % a,
        lambda: "INSERT INTO c VALUES (%d, %d, %s, %d)" % (b, b, R.choice(['NULL', str(a), str(b)]), R.randrange(900)),
        lambda: "INSERT INTO g SELECT i + %d, (SELECT MIN(id) FROM c), i FROM src WHERE i <= %d" % (b, R.choice([5, 12, 13, 40])),
        lambda: "INSERT INTO g SELECT id + %d, id, id %% 12 FROM c" % R.choice([0, 1000]),
        lambda: "INSERT INTO p SELECT i, %d, i + 1, 'u' FROM src WHERE i BETWEEN %d AND %d ON CONFLICT (id) DO UPDATE SET b = p.b + EXCLUDED.b, a = %s" % (k, a, a + n, R.choice(['p.a', 'p.a', '5'])),
        lambda: "INSERT INTO p SELECT i, i, i, 'w' FROM src WHERE i <= %d ON CONFLICT DO NOTHING" % n,
        lambda: "UPDATE p SET b = b + %d" % R.choice([1, 1, 300]),
        lambda: "UPDATE p SET b = b + 1 WHERE id %% 10 = %d" % k,
        lambda: "UPDATE p SET id = id + %d WHERE id < %d" % (R.choice([1000, 2000]), b),
        lambda: "UPDATE p SET id = %d WHERE id = %d" % (b, a),
        lambda: "UPDATE p SET a = a + 1, s = 's' || (id %% %d)" % R.choice([3, 50, 5000]),
        lambda: "UPDATE c SET v = %s" % R.choice(['NULL', 'id', 'id %% 400' % (), '5000 - id']),
        lambda: "UPDATE c SET p = %s WHERE id > %d" % (R.choice(['NULL', '(SELECT MIN(id) FROM p)', '7', 'id']), b),
        lambda: "UPDATE c SET v = 1 / (id - %d)" % b,
        lambda: "UPDATE c SET up = %s WHERE id < %d" % (R.choice(['id', 'NULL', '%d' % b]), b),
        lambda: "UPDATE g SET n = n + 1",
        lambda: "DELETE FROM p WHERE id = %d" % b, lambda: "DELETE FROM p WHERE b < %d" % a, lambda: "DELETE FROM p WHERE id > %d" % b,
        lambda: "DELETE FROM c WHERE v %% 3 = %d" % (k % 3), lambda: "DELETE FROM c WHERE id < %d" % a, lambda: "DELETE FROM %s" % R.choice(['p', 'c', 'g', 'g']),
        lambda: "MERGE INTO p USING src ON p.id = src.i WHEN MATCHED AND p.b > %d THEN DELETE WHEN MATCHED THEN UPDATE SET b = src.j WHEN NOT MATCHED AND src.i < %d THEN INSERT (id, a, b, s) VALUES (src.i, src.j, %s, 'm' || src.i)" % (b, n, R.choice(['src.i', 'src.i', 'src.i * 30'])),
        lambda: "BEGIN", lambda: "COMMIT", lambda: "ROLLBACK", lambda: "SAVEPOINT a", lambda: "ROLLBACK TO SAVEPOINT a"])()
DUMP = ['SELECT * FROM p ORDER BY id', 'SELECT * FROM c ORDER BY id', 'SELECT * FROM g ORDER BY id']
S = []
inside = False
for _ in range(N):
    s = stmt()
    if PG:
        # a failed statement ends PostgreSQL's transaction but not ours, so leave them out there
        # and it has no ON CONFLICT without a target for deferrable constraints
        while s in ('BEGIN', 'COMMIT', 'ROLLBACK', 'SAVEPOINT a', 'ROLLBACK TO SAVEPOINT a') or 'DO NOTHING' in s: s = stmt()
    S += [s] + DUMP
def slop(p):
    r = subprocess.run([p], input='\0'.join(SETUP + S).encode(), capture_output=True)
    if r.returncode: print(p, r.stderr.decode()[-1500:])
    out = r.stdout.decode().split('\n')
    bad = [o for o in out[:len(SETUP)] if o[:1] == '!']
    if bad: print('setup failed', bad)
    return out[len(SETUP):]
def pg(dsn):
    import psycopg2, psycopg2.extensions as X
    c = psycopg2.connect(dsn); c.autocommit = True; cur = c.cursor()
    cur.execute('DROP SCHEMA IF EXISTS cw CASCADE; CREATE SCHEMA cw; SET search_path = cw')
    # ANSI checks uniqueness when a statement ends; PostgreSQL does so only for deferrable constraints
    for s in SETUP: cur.execute(s.replace('UNIQUE (a, s)', 'UNIQUE (a, s) DEFERRABLE').replace('v INTEGER UNIQUE', 'v INTEGER UNIQUE DEFERRABLE'))
    out = []
    for s in S:
        try:
            cur.execute(s)
            out.append('#' + '\x01'.join('\t'.join('\\N' if v is None else str(v) for v in r) for r in cur.fetchall()) if cur.description else '=')
        except psycopg2.Error as e: out.append('!' + e.pgcode)
    return out
A, B = (pg if PG else slop)(sys.argv[1]), slop(sys.argv[2])
c = collections.Counter(); shown = 0
for i in range(0, len(S), 4):
    a, b = A[i:i + 4], B[i:i + 4]
    key = lambda x: x[0][:6] if x[0][:1] == '!' else '=' if PG else x[0]
    if a[1:] == b[1:] and key(a) == key(b): c['both fail' if a[0][:1] == '!' else 'same'] += 1; c[a[0][:6] if a[0][:1] == '!' else '='] += 1; continue
    if a[1:] == b[1:]: c['same data, other outcome'] += 1; why = 'outcome'
    else: c['DIFFERENT DATA'] += 1; why = 'DATA'
    if shown < 4: shown += 1; print('--', i // 4, why, S[i], '\n   first: ', a[0][:150], '\n   second:', b[0][:150])
    if why == 'DATA':
        for x, y, t in zip(a[1:], b[1:], 'pcg'):
            if x != y: p, q = set(x[1:].split('\x01')), set(y[1:].split('\x01')); print('   table', t, 'only first:', sorted(p - q)[:5], 'only second:', sorted(q - p)[:5])
        break
print(); [print(v, k) for k, v in c.most_common()]
