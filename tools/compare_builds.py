"""Runs random queries on two builds of slopsql and compares the rows. The second build gets an
index on every column, so this checks index use against plain scans.

  cargo build --release --example engine
  python3 tools/compare_builds.py OLD_ENGINE NEW_ENGINE [queries] [seed]

Both arguments may be the same program.
"""
import collections, os, random, subprocess, sys
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'compare_results.py')).read()
gen = src[src.index('COLS = {'):src.index('def show(v)')].replace('R.choice([9, 14, 20])', '{"t1": 7, "t2": 24, "t3": 70}[t]')
N = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
R = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
exec(gen)
IX = ['CREATE INDEX %s_%s ON %s (%s)' % (t, c.replace(', ', ''), t, c) for t in ('t1', 't2', 't3') for c in list(COLS) + ['a, b', 'd, a', 'b, c, e']]
def simple():
    """Conditions an index can serve, more often than the general generator makes them."""
    s, al = frm(R.choice([1, 2, 2, 3]))
    def cond():
        a = R.choice(al); k = R.choice(list(COLS)); t = COLS[k]; x = '%s.%s' % (a, k)
        return R.choice([lambda: '%s = %s' % (x, lit(t)), lambda: '%s %s %s' % (lit(t), R.choice(['<', '>=', '=']), x), lambda: '%s %s %s' % (x, R.choice(['<', '<=', '>', '>=']), lit(t)),
            lambda: '%s IN (%s, %s, NULL)' % (x, lit(t), lit(t)), lambda: '%s BETWEEN %s AND %s' % (x, lit(t), lit(t)), lambda: '%s = NULL' % x, lambda: '%s IS NULL' % x,
            lambda: '%s.a = %s' % (a, R.choice(['1.0', '2.5', 'CAST(3 AS BIGINT)', '(SELECT MAX(b) FROM t2)'])), lambda: '%s.a %s (SELECT MIN(z.b) FROM t3 z WHERE z.a = %s.a)' % (a, R.choice(['=', '<']), a),
            lambda: 'EXISTS (SELECT 1 FROM t3 z WHERE z.b = %s.a AND z.c > %s)' % (a, lit('num'))])()
    return 'SELECT %s FROM %s WHERE %s' % (', '.join('%s.%s' % (a, c) for a in al for c in 'abcd'), s, ' AND '.join(cond() for _ in range(R.choice([1, 2, 3])))), False
def whole():
    """Whole-table work: LIMIT, MIN and MAX, grouping, LIKE."""
    t = R.choice(['t1', 't2', 't3'])
    pat = "'%s'" % ''.join(R.choice(['%', '%', '_', 'a', 'b', 'l', 'o', 'z', ' ', 'abc', 'ell']) for _ in range(R.randrange(5)))
    w = R.choice(['', '', ' WHERE d LIKE %s' % pat, ' WHERE UPPER(d) NOT LIKE %s' % pat, ' WHERE a > %s' % lit('int'), ' WHERE c < %s AND f' % lit('num'), ' WHERE a = 99'])
    def order():
        k = R.sample(list(COLS), R.choice([1, 1, 2, 3])); d = R.choice(['', ' DESC'])
        # every column, so that the order is total up to identical rows
        return ', '.join([x + (d if R.random() < .8 else R.choice(['', ' DESC', ' NULLS FIRST', ' DESC NULLS LAST'])) for x in k] + [x for x in COLS if x not in k])
    return R.choice([
        lambda: ('SELECT a, b, c, d, e, f, g FROM %s%s ORDER BY %s%s' % (t, w, order(), R.choice([' LIMIT 1', ' LIMIT 5', ' LIMIT 40', ' LIMIT 0', ' LIMIT 3 OFFSET 2', ' OFFSET 3', ' LIMIT 1000'])), True),
        lambda: ('SELECT %s FROM %s%s ORDER BY 1%s LIMIT %d' % ((lambda c: (c, t, w, R.choice(['', ' DESC']), R.choice([1, 2, 7])))(R.choice(list(COLS) + ['a + b', 'ABS(a)', "d || 'x'"]))), True),
        lambda: ('SELECT %s FROM %s%s' % (', '.join(R.choice(['MIN(%s)', 'MAX(%s)']) % R.choice('abcdeg') for _ in range(R.choice([1, 2, 3]))) + R.choice(['', ', COUNT(*)']), t, w), False),
        lambda: ('SELECT %s, COUNT(*), SUM(c), MIN(d), COUNT(DISTINCT b), AVG(a) FILTER (WHERE b > 1) FROM %s%s GROUP BY %s' % ((lambda k: (k, t, w, k))(', '.join(R.sample('abdef', R.choice([1, 2]))))), False),
        lambda: ('SELECT COUNT(*) FROM %s WHERE d LIKE %s OR d ILIKE %s' % (t, pat, pat), False),
        lambda: ('SELECT (SELECT MAX(b) FROM %s z WHERE z.a = x.a), (SELECT d FROM t2 z WHERE z.b >= x.b ORDER BY b, d LIMIT 1) FROM %s x' % (t, t), False)])()
qs = [[query, simple, whole][i % 3](*[[R.choice([1, 2])], [], []][i % 3]) for i in range(N)]
def run(p, setup):
    r = subprocess.run([p], input='\0'.join(setup + [q for q, _ in qs]).encode(), capture_output=True)
    if r.returncode: print(p, r.stderr.decode()[-2000:])
    out = r.stdout.decode().split('\n')
    bad = [o for o in out[:len(setup)] if o[:1] == '!']
    if bad: print('setup failed', bad[:3])
    return out[len(setup):]
c = collections.Counter()
for (q, o), a, b in zip(qs, run(sys.argv[1], SETUP), run(sys.argv[2], SETUP + IX)):
    if a == b: c['identical, rejected' if a[:1] == '!' else 'identical'] += 1; continue
    if a[:1] == b[:1] == '#' and sorted(a[1:].split('\x01')) == sorted(b[1:].split('\x01')): c['same rows in another order'] += 1; continue
    k = 'one rejects' if '!' in (a[:1], b[:1]) else 'DIFFERENT ROWS'
    c[k] += 1
    if c[k] < 5: print('--', k, '\n  ', q, '\n   first: ', a[:200], '\n   second:', b[:200])
print(); [print(v, k) for k, v in c.most_common()]
