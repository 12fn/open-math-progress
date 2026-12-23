import ctypes, itertools, os
D=os.path.abspath(os.environ['ENGINE_DIR'])   # folder that holds engine.so
L=ctypes.CDLL(D+'/engine.so'); I=ctypes.c_int
def norm(c): k=c.index(min(c)); return tuple(c[k:]+c[:k])
def flat(F):
    o=[]
    for c in F: o+= [len(c),*c]
    return (I*max(1,len(o)))(*o)
def af(arcs): o=[x for a in arcs for x in a]; return (I*max(1,len(o)))(*o)
def dec(n,o):
    k=1; r=[]
    for _ in range(2):
        m=[]
        for x in range(n): l=o[k]; m.append(list(o[k+1:k+1+l])); k+=1+l
        r.append(m)
    return o[0],r[0],r[1]
def rnd(n,F,t):
    o=(I*200)(); return dec(n,o) if L.find_rnd(n,flat(F),len(F),t,o) else None
def rin(n,F,arcs,t):
    o=(I*200)(); return dec(n,o) if L.find_in(n,flat(F),len(F),af(arcs),len(arcs),t,o) else None
def exh(n,F,arcs,cap=1e6):
    o=(I*200)(); r=L.find_exh(n,flat(F),len(F),af(arcs),len(arcs),ctypes.c_double(cap),o)
    return dec(n,o) if r==1 else r
def cyc(n,arcs):
    adj=[[] for _ in range(n)]
    for a,b in arcs: adj[a].append(b)
    out=[]
    def go(s,p):
        for b in adj[p[-1]]:
            if b==s and len(p)>1: out.append(tuple(p))
            elif b>s and b not in p: go(s,p+[b])
    for s in range(n): go(s,[s])
    return out
def ca(c): return {(c[i-1],c[i]) for i in range(len(c))}
def refute(n,F,arcs):
    """a failing pair for the legal family F (all cycles inside arcs), or None after exhausting, or -1 if unknown"""
    F=sorted(F)
    for t in (300,5000):
        r=rin(n,F,arcs,t)
        if r: return check(n,F,r)
    r=rnd(n,F,5000)
    if r: return check(n,F,r)
    r=exh(n,F,arcs)
    if r==0: return None
    if r==-1:
        r=rin(n,F,arcs,300000)
        return check(n,F,r) if r else -1
    return check(n,F,r)
# slow second opinion, straight from the definitions
def core(n,F,p):
    rk=lambda a,o: p[a].index(o) if o in p[a] else (len(p[a]) if o==a else 99)
    Fs=set(F); res=[]
    def cycles(z):
        s=set(); o=[]
        for a in z:
            if a in s: continue
            c=[a]; s.add(a); u=z[a]
            while u!=a: c.append(u); s.add(u); u=z[u]
            if len(c)>1: o.append(norm(tuple(c)))
        return o
    al=[z for z in itertools.product(*[p[a]+[a] for a in range(n)]) if len(set(z))==n and all(c in Fs for c in cycles(dict(enumerate(z))))]
    for z in al:
        if not any(all(rk(c[i-1],c[i])<=rk(c[i-1],z[c[i-1]]) for i in range(len(c))) and any(z[c[i-1]]!=c[i] for i in range(len(c))) for c in F): res.append(z)
    return res
def check(n,F,r):
    i,b,a=r; c0,c1=core(n,F,b),core(n,F,a); assert c0 and c1 and b[i]==a[i]
    for q in range(n): assert [o for o in a[q] if o!=i]==[o for o in b[q] if o!=i]
    q=[q for q in range(n) if a[q]!=b[q]]; assert len(q)==1; q=q[0]; f=lambda l:l.index(i) if i in l else len(l)
    assert i in a[q] and f(a[q])<=f(b[q])
    g=lambda o:a[i].index(o) if o in a[i] else len(a[i])
    assert max(g(z[i]) for z in c1)>max(g(z[i]) for z in c0); return r
