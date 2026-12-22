"""Second reader's programs: the linear equations for a match, by signed charges.

At one locus give every sampled copy a charge, +1 on the left side of the
comparison and -1 on the right.  Going back in time, lines that meet add
their charges.  The two sides carry the same alleles exactly when every
class of identical copies has total charge 0.  So a line of charge 0 can be
dropped, and a mutation on a line of non-zero charge makes a match
impossible.  No inclusion-exclusion over pairings is used.
A state is a multiset of gametes; a gamete is its tuple of charges.
"""
from fractions import Fraction as Fr
from itertools import permutations, product
from functools import lru_cache
from collections import defaultdict


@lru_cache(None)
def canon(gs):
    gs = [g for g in gs if any(g)]
    if not gs: return ()
    L = len(gs[0]); best = None
    for p in permutations(range(L)):
        for sg in product((1,-1), repeat=L):
            t = tuple(sorted(tuple(sg[i]*g[p[i]] for i in range(L)) for g in gs))
            if best is None or t < best: best = t
    return best

def start(L, p):                      # p=1 haplotypes, p=2 genotypes
    return canon(((1,)*L,)*p + ((-1,)*L,)*p)

def lines(s): return sum(1 for g in s for x in g if x)
def add(a,b): return tuple(x+y for x,y in zip(a,b))

def words(g):
    """inheritance words on the loci that matter -> (part from slot 0, part from slot 1)"""
    pos=[i for i,x in enumerate(g) if x]
    for w in product((0,1), repeat=len(pos)):
        a=[0]*len(g); b=[0]*len(g)
        for i,x in zip(pos,w): (b if x else a)[i]=g[i]
        yield tuple(a),tuple(b), len(pos)

def stepM(s):
    """{target: {k: weight}}: weight * (N)_k / N^n, n = number of gametes"""
    L=len(s[0]); cur={(): Fr(1)}
    for g in s:
        new=defaultdict(Fr)
        for st,wt in cur.items():
            for a,b,m in words(g):
                w=wt/2**m
                for i in range(len(st)):
                    c=tuple(sorted((add(st[i][0],a),add(st[i][1],b))))
                    # the stored couple is unordered; both orders occur through the words
                    new[tuple(sorted(st[:i]+(c,)+st[i+1:]))]+=w
                new[tuple(sorted(st+(tuple(sorted((a,b))),)))]+=w
        cur=new
    out=defaultdict(lambda: defaultdict(Fr))
    for st,w in cur.items():
        out[canon(tuple(x for c in st for x in c))][len(st)]+=w
    return out

def stepU(s):
    """{target: {(k,d): weight}}: weight * (D)_k / D^d, d = number of slots used"""
    cur={((),0): Fr(1)}
    def put(st,x):
        for i in range(len(st)): yield tuple(sorted(st[:i]+(add(st[i],x),)+st[i+1:]))
        yield tuple(sorted(st+(x,)))
    for g in s:
        new=defaultdict(Fr)
        for (st,d),wt in cur.items():
            for a,b,m in words(g):
                w=wt/2**m
                use=[x for x in (a,b) if any(x)]
                for s1 in put(st,use[0]):
                    if len(use)==1: new[(s1,d+1)]+=w
                    else:
                        for s2 in put(s1,use[1]): new[(s2,d+2)]+=w
        cur=new
    out=defaultdict(lambda: defaultdict(Fr))
    for (st,d),w in cur.items(): out[canon(st)][(len(st),d)]+=w
    return out

def closure(L,p,scheme):
    f=stepM if scheme=='M' else stepU
    todo=[start(L,p)]; T={}
    while todo:
        s=todo.pop()
        if s in T or s==(): continue
        T[s]={t:dict(v) for t,v in f(s).items()}
        todo+= [t for t in T[s] if t not in T]
    return T

def ff(d,k):
    r=1
    for i in range(k): r*=d-i
    return r

def rowval(T,s,scheme,N):
    D=2*N; n=len(s); o={}
    for t,v in T[s].items():
        if scheme=='M': c=sum(w*ff(N,k) for k,w in v.items())/Fr(N)**n
        else: c=sum(w*ff(D,k)/Fr(D)**d for (k,d),w in v.items())
        if c: o[t]=c
    return o

def solve(T,L,p,scheme,N,q):
    """exact value of P, keeping only the states reachable with 2N gametes"""
    s0=start(L,p); order=[]; seen={()}; todo=[s0]; R={}
    while todo:
        s=todo.pop()
        if s in seen: continue
        seen.add(s); assert len(s)<=2*N
        R[s]=rowval(T,s,scheme,N); assert sum(R[s].values())==1
        order.append(s); todo+=list(R[s])
    order.sort(key=lambda s:(lines(s),len(s)))
    # Gaussian elimination, exact
    idx={s:i for i,s in enumerate(order)}; n=len(order)
    A=[]
    for s in order:
        f=q**lines(s); row=defaultdict(Fr); row[idx[s]]+=1; rhs=Fr(0)
        for t,c in R[s].items():
            if t==(): rhs+=f*c
            else: row[idx[t]]-=f*c
        A.append((row,rhs))
    for i in range(n):
        row,rhs=A[i]
        for j in sorted(k for k in row if k<i):
            pass
        while True:
            js=[k for k in row if k<i and row[k]]
            if not js: break
            j=min(js); m=row[j]; r2,h2=A[j]
            for k,v in r2.items():
                row[k]-=m*v
            row.pop(j,None); rhs-=m*h2
        piv=row[i]; assert piv
        A[i]=({k:v/piv for k,v in row.items() if v},rhs/piv)
    x=[None]*n
    for i in reversed(range(n)):
        row,rhs=A[i]; x[i]=rhs-sum(v*x[k] for k,v in row.items() if k!=i)
    return x[idx[s0]]

