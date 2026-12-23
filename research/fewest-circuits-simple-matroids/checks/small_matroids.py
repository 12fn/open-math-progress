"""Program A. Generates every simple matroid with at most N points (single-element extensions by modular cuts, isomorphs removed),
counts circuits from the rank function over all subsets, and tests the statements of proof.md. usage: small_matroids.py [N=8], N = 3..8"""
import sys
if not __debug__: sys.exit('refusing to run under -O: the checks are asserts')
from math import comb
from collections import defaultdict
if len(sys.argv)>2 or (len(sys.argv)==2 and sys.argv[1] not in tuple('345678')): sys.exit('usage: small_matroids.py [N], N = 3..8')
N=int(sys.argv[1]) if len(sys.argv)>1 else 8
pc=[bin(i).count('1') for i in range(1<<(N+1))]
def closure(R,m,X):
    for e in range(m):
        if not X>>e&1 and R[X|1<<e]==R[X]: X|=1<<e
    return X
def flats(R,m): return sorted({closure(R,m,X) for X in range(1<<m)},key=lambda F:(R[F],F))
def cuts(R,m):
    """all modular cuts containing no flat of rank 0 or 1 (so the new point is neither a loop nor parallel)"""
    F=flats(R,m); n=len(F); ix={f:i for i,f in enumerate(F)}
    up=[sum(1<<j for j in range(n) if F[j]&F[i]==F[i]) for i in range(n)]
    cl={}
    mod=[[ -1]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            I=F[i]&F[j]; U=R[F[i]|F[j]]
            if R[I]+U==R[F[i]]+R[F[j]]: mod[i][j]=ix[I]
    bad=sum(1<<i for i in range(n) if R[F[i]]<=1)
    def close(S,new):
        S0=S; todo=[new]
        while todo:
            a=todo.pop()
            if S>>a&1: continue
            if bad>>a&1: return None
            S|=1<<a
            for j in range(n):
                if up[a]>>j&1 and not S>>j&1: todo.append(j)
            for j in range(n):
                if S>>j&1 and mod[a][j]>=0 and not S>>mod[a][j]&1: todo.append(mod[a][j])
        return S
    out=[]
    # decide flats from the top rank down; excluded set must stay excluded
    def rec(i,S,ex):
        while i>=0 and (S>>i&1 or bad>>i&1): i-=1
        if i<0: out.append(S); return
        T=close(S,i)
        if T is not None and not T&ex: rec(i-1,T,ex)
        rec(i-1,S,ex|1<<i)
    rec(n-1,0,0)
    return [{F[i] for i in range(n) if S>>i&1} for S in out]
def extend(R,m,cut):
    Q=R[:]+[0]*(1<<m)
    for X in range(1<<m): Q[X|1<<m]=R[X]+(closure(R,m,X) not in cut)
    return Q
def circuits(R,m): return [X for X in range(1,1<<m) if R[X]==pc[X]-1 and all(R[X&~(1<<e)]==pc[X]-1 for e in range(m) if X>>e&1)]
def isomorphic(A,a,B,b,m):
    """is there a bijection of the points taking the hyperplanes A onto the hyperplanes B; a, b = colour of each point"""
    def go(i,f):
        if i==m: return {sum(1<<f[x] for x in range(m) if h>>x&1) for h in A}==B
        for j in range(m):
            if j in f or a[i]!=b[j]: continue
            g=f+[j]; img=sum(1<<x for x in g)
            # the traces on the points placed so far must agree
            if sorted(sum(1<<g[x] for x in range(i+1) if h>>x&1) for h in A)==sorted(h&img for h in B) and go(i+1,g): return True
        return False
    return len(A)==len(B) and go(0,[])
def hyper(R,m): return [F for F in flats(R,m) if R[F]==R[-1]-1]
levels={1:[[0,1]]}; best={}; connected_best={}
def comps(C,m):
    p=list(range(m))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for c in C:
        e=[i for i in range(m) if c>>i&1]
        for x in e[1:]: p[f(x)]=f(e[0])
    return len({f(i) for i in range(m)})
def S(q,c,m,r): return c-comb(q,2)*m+comb(q+1,3)*r
def T(q): return comb(q,3)-q+2
def conj(n,m):
    t=n//2
    if m==n: return 0
    M=m if n%2==0 else m-2
    s=[M//t+(i<M%t) for i in range(t)]
    return sum(comb(k,3) for k in s)+(0 if n%2==0 else 1+comb(s[-1]-1,2))
def test(R,m):
    C=circuits(R,m); r=R[-1]; c=len(C)
    best[r,m]=min(best.get((r,m),10**9),c)
    if comps(C,m)==1: connected_best[r,m]=min(connected_best.get((r,m),10**9),c)
    for q in range(1,25):
        assert S(q,c,m,r)>=0,(q,m,r,c)
        if r%2 and q>=2: assert S(q,c,m,r)>={4:1,5:4,6:14}.get(q,T(q)),(q,m,r,c)
for m in range(1,N):
    B=defaultdict(list); seen=0
    for R in levels[m]:
        test(R,m)
        for cut in cuts(R,m):
            Q=extend(R,m,cut); seen+=1
            H=set(hyper(Q,m+1)); col=[tuple(sorted(pc[h] for h in H if h>>i&1)) for i in range(m+1)]
            key=(Q[-1],tuple(sorted(pc[h] for h in H)),tuple(sorted(col)))
            if any(isomorphic(H,col,H2,col2,m+1) for H2,col2,_ in B[key]): continue
            B[key].append((H,col,Q))
    levels[m+1]=[Q for v in B.values() for *_,Q in v]
    print(m+1,'points:',len(levels[m+1]),'simple matroids from',seen,'extensions',flush=True)
    assert len(levels[m+1])=={2:1,3:2,4:4,5:9,6:26,7:101,8:950}[m+1]
for R in levels[N]: test(R,N)
for (r,m),c in sorted(best.items()):
    if r>=3:
        t=r//2; e=conj(r,m)
        if r%2 and 4*t+2<=m<=5*t+1: e-=1
        if r%2 and 5*t+2<=m<=6*t+1: e-=3
        if r%2 and 6*t+2<=m<=7*t: e-=2
        print('rank',r,'points',m,'minimum',c,'formula',e,'connected minimum',connected_best.get((r,m)))
        assert c==e
print('ALL CHECKS PASSED')
