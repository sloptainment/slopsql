"""Compares slopsql's PostgreSQL parser with the real one (libpg_query, via pglast 8).

  git clone --depth 1 -b REL_18_6 https://github.com/postgres/postgres
  pip install pglast && cargo build --release --example oracle
  python3 tools/compare_pg.py path/to/postgres
"""
import glob,re,random,subprocess,sys,collections
import pglast
from pglast import parser
stm=[]
for f in glob.glob(''+sys.argv[1]+'/**/*.sql',recursive=True):
    s=open(f,encoding='utf8',errors='replace').read().replace('\ufffd','?').replace('\0','')
    s=re.sub(r'(?ms)^(COPY\b[^;]*\bstdin\b[^;]*;)\n.*?^\\\.$',r'\1',s,flags=re.I|re.M|re.S)
    s=re.sub(r'\\(g\w*|crosstabview|watch|;|bind|parse|sendpipeline)[^\n]*',';',s)
    s=re.sub(r'(?m)^\s*\\.*$','',s)
    # split on ; using our own neutral splitter: scanner of libpg_query
    try: parts=pglast.split(s,with_parser=False)
    except Exception as e: parts=re.split(r';\s*\n',s)
    stm+=[p.strip() for p in parts if p.strip()]
stm=list(dict.fromkeys(stm)); print(len(stm),'statements')
def oracle(s):
    try: parser.parse_sql(s); return 'ok'
    except parser.ParseError as e: return 'err '+str(e.args[0])
    except Exception as e: return 'exc '+repr(e)[:80]
def ours(L):
    r=subprocess.run(['target/release/examples/oracle'],input='\0'.join(L).encode(),capture_output=True); return r.stdout.decode().split('\n')[:len(L)]
def cmp(L,label):
    A=[oracle(x) for x in L]; B=ours(L); assert len(A)==len(B),(len(A),len(B))
    c=collections.Counter(); ex=collections.defaultdict(list)
    for s,a,b in zip(L,A,B):
        k=(a[:3].strip(), b.split()[0]); 
        if k==('err','ok'): 
            m=re.sub(r'"[^"]*"','"…"',a[4:90]); k=k+(('SYNTAX' if 'syntax error' in a else m),)
        c[k]+=1; ex[k].append((s[:160],a[:90],b[:120]))
    print('==',label)
    for k,v in c.most_common(): print(v,k)
    for k in ex:
        if k in(('ok','ok'),('err','err')) or (len(k)==3 and k[2]!='SYNTAX'): continue
        for e in ex[k][:6]: print('  ',k,e)
cmp(stm,'regress')
random.seed(7); mut=[]
tok=re.compile(r"\s+|\w+|'[^']*'|\"[^\"]*\"|.",re.S)
pool=[t for s in random.sample(stm,3000) for t in tok.findall(s) if t.strip()]
for s in random.choices([x for x in stm if len(x)<600],k=40000):
    t=tok.findall(s); i=random.randrange(len(t)); o=random.random()
    if o<.35: del t[i]
    elif o<.7: t[i]=random.choice(pool)
    elif o<.9: t.insert(i,' '+random.choice(pool)+' ')
    else: j=random.randrange(len(t)); t[i],t[j]=t[j],t[i]
    m=''.join(t)
    if '\0' not in m and m.strip(): mut.append(m)
cmp(mut,'mutated')
