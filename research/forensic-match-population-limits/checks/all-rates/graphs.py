"""Graphs of centered conditional match moments. Edge lists use single digit vertices."""
from functools import lru_cache
from itertools import product, permutations
from collections import Counter,defaultdict
from fractions import Fraction as F

def parts(n):
    """Restricted growth words, one per partition of n positions."""
    if n==0:
        yield ()
        return
    for p in parts(n-1):
        for j in range(max(p,default=-1)+2):
            yield p+(j,)

def canonical(edges):
    ids={}
    def norm(x): return ids.setdefault(x,len(ids))
    return canon(tuple(sorted(tuple(sorted((norm(i),norm(j)))) for i,j in edges)))

@lru_cache(None)
def canon(E):
    """Order vertices by decreasing degree, then minimize over the ties."""
    d=Counter(v for e in E for v in e)
    blocks=[tuple(i for i in d if d[i]==k) for k in sorted(set(d.values()),reverse=True)]
    if len(d)==len(E)*2: return ''.join(map(str,range(len(d))))
    def code(p):
        pos={i:j for j,i in enumerate(sum(p,()))}
        return ''.join(str(x) for e in sorted(tuple(sorted([pos[i],pos[j]])) for i,j in E) for x in e)
    return min(code(p) for p in product(*(permutations(b) for b in blocks)))

def es(g):
    return [(int(i),int(j)) for i,j in zip(g[::2],g[1::2])]

@lru_cache(None)
def allgraphs(k):
    return sorted({canonical(es(''.join(map(str,p)))) for p in parts(2*k)
                   if all(i!=j for i,j in zip(p[::2],p[1::2]))})

def mul(a,b):
    p=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    return p

@lru_cache(None)
def assignments(v,a):
    # (N)_a / N^v, N=1/(2c)
    p=[0]*(v-a)+[2**(v-a)]
    for j in range(1,a):p=mul(p,[1,-2*j])
    return p

@lru_cache(None)
def transmission(pattern):
    # a multigraph with possible loops on couples
    ct=Counter()
    for bits in product(range(2),repeat=len(pattern)):
        labels=[2*x+y for x,y in zip(pattern,bits)]
        ct[canonical((i,j) for i,j in zip(labels[::2],labels[1::2]) if i!=j)]+=1
    return ct

@lru_cache(None)
def raw(g):
    """Transition before subtracting c, with diagonal values equal to one."""
    by=Counter()
    v=len(set(g))
    for p in parts(v):
        by[tuple(p[int(i)] for i in g)]+=1
    out=defaultdict(Counter)
    for pattern,t in by.items():
        a=len(set(pattern))
        for h,w in transmission(pattern).items():
            for i,u in enumerate(assignments(v,a)):
                out[h][i]+=F(t*w*u,2**len(g))
    return out

@lru_cache(None)
def row(g):
    """Expand the centered product first, then assign couples on each subgraph."""
    e=es(g)
    out=defaultdict(Counter)
    for bits in product(range(2),repeat=len(e)):
        f=canonical(z for z,b in zip(e,bits) if b)
        shift=bits.count(0)
        for h,p in raw(f).items():
            for j,u in p.items():out[h][j+shift]+=(-1)**shift*u
    return {h:{i:u for i,u in p.items() if u} for h,p in out.items() if any(p.values())}

def solve(mat):
    for i in range(len(mat)):
        a=mat[i][i]
        mat[i]=[x/a for x in mat[i]]
        for j,r in enumerate(mat):
            if j!=i:
                w=r[i]
                mat[j]=[x-w*y for x,y in zip(r,mat[i])]
    return [r[-1] for r in mat]
