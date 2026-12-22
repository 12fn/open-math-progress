"""Independent table: sum over cycle types lambda of (B,G), by contracting the gene edges.
S(lam) = sum over gene matchings I with c(I,B)=1 of u^{c(I,G)}, (B,G) of type lam. By symmetry
sum over G of type lam, I fixed = |C_lam| S(lam)/(2n-2)!!.  s(b) by memoised brute force."""
import sys
from functools import lru_cache
from math import factorial
from collections import Counter
sys.setrecursionlimit(100000)
def add(a,b,c):
    if len(a)<len(b): a+= [0]*(len(b)-len(a))
    for i,x in enumerate(b): a[i]+=c*x
    return a
@lru_cache(None)
def S(lam):
    if lam==(1,): return (0,1)
    j=lam[0]; rest=lam[1:]; out=[]
    def rec(new,c=1,shift=0):
        nonlocal out
        out=add(out,(0,)*shift+S(tuple(sorted(new,reverse=True))),c)
    for i in range(1,j):              # odd positions; i=0 closes a B-cycle early: forbidden
        rest2=j-1-i
        if rest2: rec(rest+(i,rest2))
        else: rec(rest+(i,),1,1)
    if j>1: rec(rest+(j-1,),j-1)      # even positions
    for jj,m in Counter(rest).items():
        r=list(rest); r.remove(jj); rec(tuple(r)+(j+jj-1,),2*jj*m)
    return tuple(out)
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def scorer(q):
    # all good groups that are nonempty multisets of size<=q (no minimality used): brute force
    groups=[]
    def gen(i,left,sm,v):
        if i==q:
            if sum(v) and (sm-1)%q==0: groups.append(tuple(v))
            return
        for c in range(left+1): gen(i+1,left-c,sm+c*i,v+[c])
    gen(0,q,0,[])
    @lru_cache(None)
    def s(b):
        # drop one occurrence of the first present residue, or put it in some group
        i=next((i for i,x in enumerate(b) if x),None)
        if i is None: return 0
        best=s(b[:i]+(b[i]-1,)+b[i+1:])
        for g in groups:
            if g[i] and all(x>=y for x,y in zip(b,g)):
                best=max(best,1+s(tuple(x-y for x,y in zip(b,g))))
        return best
    return s
SC={}
def table(n,k):
    q=k-1
    H=[[0]*n for _ in range(n+1)]
    dd=2**(n-1)*factorial(n-1)
    for lam in parts(n):
        c=2**n*factorial(n)
        for j,m in Counter(lam).items(): c//=(2*j)**m*factorial(m)
        b=[0]*q
        for x in lam: b[x%q]+=1
        if q<=8: 
            s=SC.setdefault(q,scorer(q))(tuple(b))
        else: s=packs(lam,q)
        d=-(-(n-s)//q)
        for h,x in enumerate(S(lam)):
            if x:
                y=c*x; assert y%dd==0; H[h][d]+=y//dd
    return H
@lru_cache(None)
def packs(lam,q):    # large q: subset brute force over parts
    if not lam: return 0
    best=packs(lam[1:],q); r=lam[1:]
    seen=set()
    for mask in range(1<<len(r)):
        g=[r[i] for i in range(len(r)) if mask>>i&1]
        if (lam[0]+sum(g)-1)%q==0:
            rem=tuple(r[i] for i in range(len(r)) if not mask>>i&1)
            if rem not in seen:
                seen.add(rem); best=max(best,1+packs(rem,q))
    return best
if __name__=="__main__":
    for spec in sys.argv[1:]:
        n,k=map(int,spec.split(","))
        for h,row in enumerate(table(n,k)):
            if h: print(n,k,h,*row,flush=True)
