"""Runs random queries on slopsql and on a real PostgreSQL server and compares the rows.

  cargo build --release --example engine
  python3 tools/compare_results.py 'host=/tmp port=5499 user=postgres' [queries] [seed]
"""
import collections, random, subprocess, sys
import psycopg2

conn = psycopg2.connect(sys.argv[1]); conn.autocommit = True
N = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
R = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)

COLS = {'a': 'int', 'b': 'int', 'c': 'num', 'd': 'text', 'e': 'date', 'f': 'bool', 'g': 'dbl'}
TYPES = {'int': 'INTEGER', 'num': 'NUMERIC(8,2)', 'text': 'VARCHAR(20)', 'date': 'DATE', 'bool': 'BOOLEAN', 'dbl': 'DOUBLE PRECISION'}
def lit(t):
    if t == 'int': return str(R.choice([0, 1, 2, 3, 5, 7, -1, -4, 10]))
    if t == 'num': return R.choice(['0.5', '1.25', '-2.50', '10.00', '3.1', '0.00'])
    if t == 'text': return R.choice(["'x'", "'abc'", "'Hello'", "''", "'a b'", "'zz'", "'ABC'", "' pad '"])
    if t == 'date': return "DATE '%d-%02d-%02d'" % (R.choice([1999, 2020, 2024]), R.choice([1, 2, 12]), R.choice([1, 15, 28, 29][:4 if False else 3]))
    if t == 'bool': return R.choice(['TRUE', 'FALSE'])
    return R.choice(['CAST(1.5 AS DOUBLE PRECISION)', 'CAST(-0.25 AS DOUBLE PRECISION)', 'CAST(100 AS DOUBLE PRECISION)'])
SETUP = []
for t in ('t1', 't2', 't3'):
    SETUP.append('CREATE TABLE %s (%s)' % (t, ', '.join('%s %s' % (c, TYPES[k]) for c, k in COLS.items())))
    for _ in range(R.choice([9, 14, 20])):
        SETUP.append('INSERT INTO %s VALUES (%s)' % (t, ', '.join('NULL' if R.random() < .18 else lit(k) for k in COLS.values())))
SETUP.append('CREATE VIEW v1 (a, n) AS SELECT a, COUNT(*) FROM t1 GROUP BY a')

def col(sc, t):
    o = ['%s.%s' % (a, c) for a in sc for c, k in COLS.items() if k == t]
    return R.choice(o) if o else lit(t)
def ex(sc, t, d):
    p = R.random()
    if d <= 0 or p < .25: return col(sc, t) if sc and R.random() < .8 else lit(t)
    e = lambda t: ex(sc, t, d - 1)
    if p < .33: return 'CASE WHEN %s THEN %s ELSE %s END' % (e('bool'), e(t), e(t))
    if p < .38: return 'COALESCE(%s, %s)' % (e(t), e(t))
    if p < .41: return 'NULLIF(%s, %s)' % (e(t), e(t))
    if p < .45 and d > 1:
        a = 's%d' % R.randrange(1000)
        ag = {'int': R.choice(['MAX', 'MIN']), 'bool': 'BOOL_OR'}.get(t, 'MIN')
        return '(SELECT %s(%s) FROM %s AS %s WHERE %s)' % (ag, ex([a], t, d - 2), R.choice(['t1', 't2', 't3']), a, ex(sc + [a], 'bool', d - 2))
    if t == 'int':
        return R.choice([lambda: '(%s %s %s)' % (e('int'), R.choice('+-*'), e('int')), lambda: '(%s / %s)' % (e('int'), R.choice(['2', '3', '-2'])), lambda: 'MOD(%s, 3)' % e('int'),
            lambda: 'ABS(%s)' % e('int'), lambda: 'CHAR_LENGTH(%s)' % e('text'), lambda: '(%s - %s)' % (e('date'), e('date')), lambda: 'POSITION(%s IN %s)' % (e('text'), e('text')),
            lambda: 'CAST(%s AS INTEGER)' % e('num'), lambda: '(- %s)' % e('int'), lambda: 'CAST(EXTRACT(%s FROM %s) AS INTEGER)' % (R.choice(['YEAR', 'MONTH', 'DAY', 'DOW', 'DOY', 'WEEK', 'QUARTER']), e('date'))])()
    if t == 'num':
        return R.choice([lambda: '(%s %s %s)' % (e('num'), R.choice('+-*'), e(R.choice(['num', 'int']))), lambda: '(%s / %s)' % (e('num'), R.choice(['3', '1.7', '-0.04'])), lambda: 'ROUND(%s, %d)' % (e('num'), R.choice([0, 1, 3, -1])),
            lambda: 'FLOOR(%s)' % e('num'), lambda: 'CEILING(%s)' % e('num'), lambda: 'CAST(%s AS NUMERIC(12,3))' % e('int'), lambda: 'TRUNC(%s, 1)' % e('num')])()
    if t == 'text':
        return R.choice([lambda: '(%s || %s)' % (e('text'), e('text')), lambda: 'UPPER(%s)' % e('text'), lambda: 'LOWER(%s)' % e('text'), lambda: 'SUBSTRING(%s FROM %s FOR %d)' % (e('text'), e('int'), R.randrange(4)),
            lambda: 'TRIM(%s)' % e('text'), lambda: 'CAST(%s AS VARCHAR(30))' % e(R.choice(['int', 'num', 'date', 'bool'])), lambda: 'LPAD(%s, 5, %s)' % (e('text'), "'*-'"), lambda: 'REPLACE(%s, %s, %s)' % (e('text'), "'a'", "'__'"),
            lambda: "OVERLAY(%s PLACING 'QQ' FROM 2)" % e('text'), lambda: 'LEFT(%s, %s)' % (e('text'), lit('int')), lambda: 'REVERSE(%s)' % e('text')])()
    if t == 'date':
        return R.choice([lambda: '(%s + %s)' % (e('date'), lit('int')), lambda: 'CAST(%s + INTERVAL \'%d\' %s AS DATE)' % (e('date'), R.choice([1, 13, -2]), R.choice(['DAY', 'MONTH', 'YEAR']))])()
    if t == 'dbl': return R.choice([lambda: '(%s %s %s)' % (e('dbl'), R.choice('+-*'), e('dbl')), lambda: 'CAST(%s AS DOUBLE PRECISION)' % e('int'), lambda: 'ABS(%s)' % e('dbl')])()
    k = R.choice(['int', 'num', 'text', 'date', 'dbl', 'int'])
    s = R.choice(['t1', 't2', 't3'])
    a = 'q%d' % R.randrange(1000)
    return R.choice([lambda: '(%s %s %s)' % (e(k), R.choice(['=', '<>', '<', '<=', '>', '>=']), e(k)), lambda: '(%s AND %s)' % (e('bool'), e('bool')), lambda: '(%s OR %s)' % (e('bool'), e('bool')), lambda: '(NOT %s)' % e('bool'),
        lambda: '(%s IS %sNULL)' % (e(k), R.choice(['', 'NOT '])), lambda: '(%s %sIN (%s, %s, %s))' % (e(k), R.choice(['', 'NOT ']), e(k), lit(k), R.choice([lit(k), 'NULL'])), lambda: '(%s BETWEEN %s AND %s)' % (e(k), e(k), e(k)),
        lambda: "(%s LIKE %s)" % (e('text'), R.choice(["'%a%'", "'_b%'", "'H_llo'", "'%'", "''"])), lambda: '(%s IS %s)' % (e('bool'), R.choice(['TRUE', 'NOT TRUE', 'FALSE', 'UNKNOWN', 'NOT UNKNOWN'])), lambda: '(%s IS %sDISTINCT FROM %s)' % (e(k), R.choice(['', 'NOT ']), e(k)),
        lambda: '(%sEXISTS (SELECT 1 FROM %s AS %s WHERE %s))' % (R.choice(['', 'NOT ']), s, a, ex(sc + [a], 'bool', d - 2)),
        lambda: '(%s %sIN (SELECT %s FROM %s AS %s WHERE %s))' % (e(k), R.choice(['', 'NOT ']), ex([a], k, 1), s, a, ex(sc + [a], 'bool', d - 2)),
        lambda: '(%s %s %s (SELECT %s FROM %s AS %s))' % (e(k), R.choice(['=', '<', '>=', '<>']), R.choice(['ANY', 'ALL']), ex([a], k, 1), s, a),
        lambda: '((%s, %s) %s (%s, %s))' % (e('int'), e(k), R.choice(['=', '<>', '<', '>=']), e('int'), e(k))])()
def frm(n):
    al = ['x%d' % i for i in range(n)]
    s = '%s AS x0' % R.choice(['t1', 't2', 't3'])
    for i in range(1, n):
        t = '%s AS x%d' % (R.choice(['t1', 't2', 't3']), i)
        j = R.choice(['JOIN', 'LEFT JOIN', 'RIGHT JOIN', 'CROSS JOIN', ',', 'FULL JOIN'])
        k = R.choice(['a', 'b', 'd', 'e'])
        on = 'x%d.%s = x%d.%s' % (R.randrange(i), k, i, k)
        if j in (',', 'CROSS JOIN'): s += (', ' if j == ',' else ' CROSS JOIN ') + t; continue
        if ', ' in s: on = 'x%d.%s = x%d.%s' % (i - 1, k, i, k)
        if j != 'FULL JOIN' and R.random() < .4 and ', ' not in s: on += ' AND ' + ex(al[:i + 1], 'bool', 1)
        s += ' %s %s ON %s' % (j, t, on)
    return s, al
T = list(TYPES)
def query(d=3):
    p = R.random()
    if p < .1:
        ts = [R.choice(T[:5]) for _ in range(2)]
        q = lambda: 'SELECT %s FROM t%d AS x0' % (', '.join(ex(['x0'], t, 1) for t in ts), R.randrange(1, 4))
        return '%s %s %s' % (q(), R.choice(['UNION', 'UNION ALL', 'EXCEPT', 'EXCEPT ALL', 'INTERSECT', 'INTERSECT ALL']), q()), False
    s, al = frm(R.choice([1, 1, 2, 2, 3]))
    w = ' WHERE ' + ex(al, 'bool', d) if R.random() < .6 else ''
    if p < .4:
        ks = [ex(al, R.choice(T[:5]), 1) for _ in range(R.choice([0, 1, 2]))]
        ks = [k for k in ks if any(a + '.' in k for a in al)]
        def ag():
            t = R.choice(['int', 'num'])
            f = ' FILTER (WHERE %s)' % ex(al, 'bool', 1) if R.random() < .2 else ''
            return R.choice([lambda: 'COUNT(*)', lambda: 'COUNT(%s%s)' % (R.choice(['', 'DISTINCT ']), ex(al, R.choice(T), 1)), lambda: 'SUM(%s%s)' % (R.choice(['', 'DISTINCT ']), ex(al, t, 1)), lambda: 'AVG(%s)' % ex(al, t, 1),
                lambda: 'MIN(%s)' % ex(al, R.choice(['int', 'num', 'text', 'date']), 1), lambda: 'MAX(%s)' % ex(al, R.choice(['int', 'num', 'text', 'date']), 1), lambda: 'EVERY(%s)' % ex(al, 'bool', 1)])() + f
        it = ks + [ag() for _ in range(R.choice([1, 2]))]
        g = ''
        if ks: g = ' GROUP BY ' + R.choice([', '.join(ks), 'ROLLUP (%s)' % ', '.join(ks), 'CUBE (%s)' % ', '.join(ks), 'GROUPING SETS ((%s), ())' % ', '.join(ks)] if R.random() < .4 else [', '.join(ks)])
        h = ' HAVING %s %s %s' % (ag().replace('EVERY', 'COUNT').replace('MIN', 'COUNT').replace('MAX', 'COUNT').replace('AVG', 'COUNT').replace('SUM', 'COUNT'), R.choice('<>'), R.choice('0123')) if R.random() < .3 else ''
        return 'SELECT %s FROM %s%s%s%s' % (', '.join(it), s, w, g, h), False
    it = [ex(al, R.choice(T), d) for _ in range(R.choice([1, 2, 3]))]
    if p < .6:
        key = ', '.join('%s.%s' % (a, c) for a in al for c in COLS)  # a total order, up to identical rows
        o = '%s%s' % (R.choice(['', ex(al, R.choice(T[:5]), 1) + R.choice(['', ' DESC', ' NULLS FIRST', ' DESC NULLS LAST']) + ', ']), key)
        pt = 'PARTITION BY %s ' % ex(al, R.choice(['int', 'bool', 'text']), 1) if R.random() < .6 else ''
        fr = R.choice(['', '', ' ROWS BETWEEN 2 PRECEDING AND CURRENT ROW', ' ROWS BETWEEN 1 PRECEDING AND 1 FOLLOWING', ' ROWS BETWEEN CURRENT ROW AND UNBOUNDED FOLLOWING', ' GROUPS BETWEEN 1 PRECEDING AND 1 FOLLOWING', ' ROWS BETWEEN 3 FOLLOWING AND 5 FOLLOWING', ' RANGE BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING', ' ROWS BETWEEN 2 PRECEDING AND 2 FOLLOWING EXCLUDE CURRENT ROW', ' GROUPS BETWEEN UNBOUNDED PRECEDING AND 1 FOLLOWING EXCLUDE TIES'])
        f = R.choice(['ROW_NUMBER()', 'RANK()', 'DENSE_RANK()', 'NTILE(3)', 'CUME_DIST()', 'PERCENT_RANK()'] + ['%s(%s)' % (x, ex(al, 'int', 1)) for x in ['LAG', 'LEAD', 'FIRST_VALUE', 'LAST_VALUE', 'SUM', 'COUNT', 'MIN', 'MAX', 'AVG']] + ['NTH_VALUE(%s, 2)' % ex(al, 'text', 1)])
        if f[:3] in ('ROW', 'RAN', 'DEN', 'NTI', 'CUM', 'PER', 'LAG', 'LEA'): fr = ''
        it.append('%s OVER (%sORDER BY %s%s)' % (f, pt, o, fr))
        if R.random() < .3:
            v = R.choice(['a', 'c', 'e'])
            it.append("SUM(x0.b) OVER (ORDER BY x0.%s %s RANGE BETWEEN %s PRECEDING AND %s FOLLOWING)" % (v, R.choice(['', 'DESC']), *(['2', '1'] if v != 'e' else ["INTERVAL '40' DAY", "INTERVAL '1' MONTH"])))
    q = 'SELECT %s%s FROM %s%s' % ('DISTINCT ' if R.random() < .15 else '', ', '.join(it), s, w)
    if R.random() < .3 and 'DISTINCT ' not in q[:16]:
        q += ' ORDER BY ' + ', '.join('%d%s' % (i + 1, R.choice(['', ' DESC', ' NULLS FIRST', ' DESC NULLS LAST'])) for i in range(len(it)))
        if R.random() < .5: q += R.choice([' FETCH FIRST 3 ROWS ONLY', ' OFFSET 2 ROWS FETCH NEXT 4 ROWS ONLY', ' LIMIT 5', ' OFFSET 1'])
        return q, True
    if R.random() < .15: q = 'WITH w AS (%s) SELECT COUNT(*) FROM w AS z1 CROSS JOIN w AS z2' % q.replace('SELECT ', 'SELECT 1 AS k0, ', 1).replace('DISTINCT ', '') if False else q
    return q, False

def show(v):
    if v is None: return '\\N'
    return v
cur = conn.cursor()
cur.execute('DROP SCHEMA IF EXISTS cmp CASCADE; CREATE SCHEMA cmp; SET search_path = cmp; SET extra_float_digits = 1')
import psycopg2.extensions as X
for oid in list(X.string_types): pass
TEXT = X.new_type((16, 20, 21, 23, 25, 700, 701, 1042, 1043, 1082, 1083, 1114, 1186, 1700, 705), 'RAW', lambda v, c: v)
X.register_type(TEXT, conn)
qs = [query(R.choice([1, 2, 3])) for _ in range(N)]
for s in SETUP: cur.execute(s)
pg = []
for q, _ in qs:
    try: cur.execute(q); pg.append(('#', ['\t'.join(show(v) for v in r) for r in cur.fetchall()]))
    except psycopg2.Error as e: pg.append(('!', e.pgcode + ' ' + e.pgerror.split('\n')[0]))
r = subprocess.run(['target/release/examples/engine'], input='\0'.join(SETUP + [q for q, _ in qs]).encode(), capture_output=True)
out = r.stdout.decode().split('\n')
if r.returncode: print(r.stderr.decode()[-2000:])
bad = [(s, o) for s, o in zip(SETUP, out) if o[:1] == '!']
if bad: print('setup failed', bad[:3])
out = out[len(SETUP):]
def close(a, b):
    if a == b: return True
    x, y = a.split('\t'), b.split('\t')
    if len(x) != len(y): return False
    for p, q in zip(x, y):
        if p != q:
            try:
                if abs(float(p) - float(q)) > 1e-9 * max(1, abs(float(p))) or 'e' not in p + q and '.' not in p + q: return False
                if len(p.split('.')[-1]) == len(q.split('.')[-1]) and len(p) < 24 and False: return False
            except ValueError: return False
    return True
c = collections.Counter(); shown = collections.Counter()
for (q, o), (k, p), m in zip(qs, pg, out):
    mk = m[:1]
    if k == '!' and mk == '!': c['both reject'] += 1; continue
    if k == '#' and mk == '#':
        mine = m[1:].split('\x01') if len(m) > 1 or len(p) == 1 else []
        a, b = (p, mine) if o else (sorted(p), sorted(mine))
        if len(a) == len(b) and all(close(x, y) for x, y in zip(a, b)): c['same rows'] += 1; continue
        kind = 'DIFFERENT ROWS'; d = '\n   pg:   %s\n   mine: %s' % ([x for x in a if x not in b][:3] or len(a), [x for x in b if x not in a][:3] or len(b))
    elif k == '!': kind = 'pg rejects: ' + p[:60]; d = ''
    else: kind = 'slopsql rejects: ' + m[:70]; d = ''
    c[kind] += 1
    if shown[kind[:28]] < 6: shown[kind[:28]] += 1; print('--', kind, '\n  ', q, d)
print(); [print(v, k) for k, v in c.most_common(25)]
