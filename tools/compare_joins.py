"""Random joins of up to six sources on two builds of slopsql, or on slopsql and PostgreSQL.

  cargo build --release --example engine
  python3 tools/compare_joins.py OLD_ENGINE NEW_ENGINE [queries] [seed]
  python3 tools/compare_joins.py 'host=/tmp port=5499 user=postgres' NEW_ENGINE [queries] [seed]
"""
import collections, random, subprocess, sys
N = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
R = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
SIZE = {'ta': 3, 'tb': 9, 'tc': 30, 'td': 120, 'te': 0}
COLS = ['id', 'k', 'v', 's']
SETUP = ['CREATE TABLE %s (id INTEGER PRIMARY KEY, k INTEGER, v NUMERIC(6,1), s VARCHAR(8))' % t for t in SIZE]
for t, n in SIZE.items():
    for i in range(n): SETUP.append('INSERT INTO %s VALUES (%d, %s, %s, %s)' % (t, i, R.choice(['NULL', R.randrange(8), R.randrange(8), R.randrange(12), R.randrange(40)]), R.choice(['NULL', '%d.0' % R.randrange(12), '2.5']), R.choice(['NULL', "'s%d'" % R.randrange(9)])))
IX = ['CREATE INDEX tb_k ON tb (k)', 'CREATE INDEX tc_k ON tc (k, v)', 'CREATE INDEX td_k ON td (k)', 'CREATE INDEX td_s ON td (s, id)', 'CREATE INDEX tc_v ON tc (v)']

def query():
    names = iter('x%d' % i for i in range(20))
    def col(al, kinds='idkv'): return '%s.%s' % (R.choice(al), R.choice([c for c in COLS if c[0] in kinds]))
    def cond(al, new):
        """A condition joining `new` to the sources in `al`."""
        a, b = R.choice(al), R.choice(new)
        return R.choice([lambda: '%s.%s = %s.%s' % (a, R.choice(['id', 'k', 'v']), b, R.choice(['id', 'k', 'v'])), lambda: '%s.%s = %s.%s' % (b, R.choice(['id', 'k']), a, R.choice(['id', 'k'])), lambda: '%s.%s = %s.%s' % (b, R.choice(['id', 'k']), a, R.choice(['id', 'k'])),
            lambda: '%s.s = %s.s' % (a, b), lambda: '%s.k = %s.id + 1' % (a, b), lambda: '%s.id + %s.k = %s.k' % (a, R.choice(al), b), lambda: '%s.k = %s.k AND %s.s = %s.s' % (a, b, b, a)])()
    def one(al):
        x = col(al)
        return R.choice([lambda: '%s = %d' % (x, R.randrange(8)), lambda: '%s < %d' % (x, R.randrange(5, 60)), lambda: '%s > 1' % x, lambda: "%s.s IN ('s1', 's4')" % R.choice(al), lambda: '%s <> %s' % (x, col(al)), lambda: '(%s = 3 OR %s IS NULL)' % (x, col(al)),
            lambda: 'EXISTS (SELECT 1 FROM tb z WHERE z.k = %s)' % x, lambda: '%s > (SELECT MIN(z.k) FROM tc z WHERE z.id > %s)' % (x, col(al)), lambda: '%s IN (SELECT z.k FROM tb z)' % x])()
    def leaf():
        a = next(names); t = R.choice(list(SIZE)[:4] * 15 + ['te'])
        if R.random() < .12: return '(SELECT id, k, v, s FROM %s WHERE id > %d) AS %s' % (t, R.randrange(4), a), [a]
        return '%s AS %s' % (t, a), [a]
    def tree(n):
        if n == 1: return leaf()
        m = n - 1 if R.random() < .7 else R.randrange(1, n)
        (l, la), (r, ra) = tree(m), tree(n - m)
        if n - m > 1: r = '(%s)' % r
        j = R.choice(['JOIN'] * 6 + ['LEFT JOIN', 'LEFT JOIN', 'RIGHT JOIN', 'FULL JOIN'])
        if j != 'FULL JOIN' and R.random() < .2: on = ' AND ' + one(la + ra)
        else: on = ''
        return '%s %s %s ON %s%s' % (l, j, r, cond(la, ra), on), la + ra
    if R.random() < .2:
        # merged columns: k appears once, whatever the order
        n = R.choice([2, 3, 4]); al = ['x%d' % i for i in range(n)]
        f = '%s AS x0' % R.choice(['ta', 'tb', 'tc'])
        for a in al[1:]: f += ' %s %s AS %s %s' % (R.choice(['JOIN', 'JOIN', 'JOIN', 'LEFT JOIN']), R.choice(['ta', 'tb', 'tc', 'td']), a, 'USING (%s)' % R.choice(['k', 'k', 'k, s'] if '(k, s)' not in f else ['k', 'k, s']))
        return 'SELECT k, %s FROM %s WHERE %s' % (', '.join(a + '.id' for a in al), f, R.choice(['k > 2', 'k = 5', one(al), 'x0.id < 9 AND k IS NOT NULL']))
    f, al = tree(R.choice([2, 3, 3, 4, 4, 5, 6]))
    w = [one(al) for _ in range(R.choice([0, 0, 0, 1, 1, 2]))]
    if R.random() < .5:
        for _ in range(R.choice([1, 2])):
            g, ga = tree(R.choice([1, 1, 2])); w.append(cond(al, ga)); f += ', ' + g; al = al + ga
        R.shuffle(w)
    out = R.choice(['*', ', '.join('%s.id' % a for a in al), ', '.join(col(al, 'idkvs') for _ in range(4)), 'COUNT(*), SUM(%s), MAX(%s)' % (col(al), col(al))])
    return 'SELECT %s FROM %s%s' % (out, f, ' WHERE ' + ' AND '.join(w) if w else '')
qs = [query() for _ in range(N)]

def slop(p, setup):
    r = subprocess.run([p], input='\0'.join(setup + qs).encode(), capture_output=True)
    if r.returncode: print(p, r.stderr.decode()[-1500:])
    out = r.stdout.decode().split('\n')
    bad = [o for o in out[:len(setup)] if o[:1] == '!']
    if bad: print('setup failed', bad[:3])
    return out[len(setup):]
def pg(dsn):
    import psycopg2, psycopg2.extensions as X
    c = psycopg2.connect(dsn); c.autocommit = True; cur = c.cursor()
    cur.execute("DROP SCHEMA IF EXISTS cj CASCADE; CREATE SCHEMA cj; SET search_path = cj; SET statement_timeout = '20s'")
    X.register_type(X.new_type((20, 21, 23, 25, 1043, 1700), 'RAW', lambda v, c: v), c)
    for s in SETUP + IX + ['ANALYZE']: cur.execute(s)
    out = []
    for q in qs:
        try: cur.execute(q); out.append('#' + '\x01'.join('\t'.join('\\N' if v is None else v for v in r) for r in cur.fetchall()))
        except psycopg2.Error as e: out.append('!' + e.pgcode)
    return out
A = pg(sys.argv[1]) if '=' in sys.argv[1] else slop(sys.argv[1], SETUP)
B = slop(sys.argv[2], SETUP + IX)
c = collections.Counter()
for q, a, b in zip(qs, A, B):
    if a[:1] == b[:1] == '!': c['both reject'] += 1; continue
    if a[:1] == b[:1] and sorted(a[1:].split('\x01')) == sorted(b[1:].split('\x01')): c['same rows' if len(a) > 1 else 'same, empty'] += 1; continue
    k = 'one rejects' if '!' in (a[:1], b[:1]) else 'DIFFERENT ROWS'
    c[k] += 1
    if c[k] < 5: print('--', k, '\n  ', q, '\n   first: ', a[:200].replace('\x01', ' / '), '\n   second:', b[:200].replace('\x01', ' / '))
print(); [print(v, k) for k, v in c.most_common()]
