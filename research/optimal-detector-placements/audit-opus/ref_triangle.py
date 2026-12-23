"""Referee program 2: Conjecture 5.1 for 6<=M<=8 (and M=5 without 311), all real 0<=f<=d<=1, every N>=M.
Independent of the author's certificate: no charts, no certificate file.  The closed triangle (0,0),(0,1),(1,1) is bisected into triangles;
on each one, [V_s(c)-V_s(w)]/(d-f) is written in the triangular Bernstein basis (exact integers) and all coefficients must be >=0, for every
order cell s whose t can occur on the triangle and every w outside the chain."""
import sys
from fractions import Fraction as F
from itertools import product
from math import comb,factorial
from functools import lru_cache
CH={5:[(5,),(4,1),(3,2),(2,2,1),(2,1,1,1)],
 6:[(6,),(5,1),(4,2),(3,2,1),(2,2,1,1),(2,1,1,1,1)],
 7:[(7,),(6,1),(5,2),(4,3),(4,2,1),(3,3,1),(3,2,2),(3,2,1,1),(2,2,2,1),(2,2,1,1,1),(2,1,1,1,1,1)],
 8:[(8,),(7,1),(6,2),(5,3),(4,3,1),(4,2,2),(3,3,2),(3,2,2,1),(3,2,1,1,1),(2,2,2,1,1),(2,2,1,1,1,1),(2,1,1,1,1,1,1)]}
def parts(n,m):
    if n==0: yield(); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def run(M):
    chain=CH[M]; uni=(1,)*M; full=chain+[uni]
    for a,b in zip(full,full[1:]): assert all(sum(a[:i])>=sum(b[:i]) for i in range(1,M+1))
    W=[p for p in parts(M,M) if p not in full]
    thr=sorted({F(a,b) for a in range(1,M) for b in range(1,M+1-a)}); nc=len(thr)+1
    reps=[thr[0]/2]+[(x+y)/2 for x,y in zip(thr,thr[1:])]+[thr[-1]+1]
    @lru_cache(None)
    def poly(v,s):
        """coefficients of f^i d^j of V_s(v): E_0-type sum over alarm vectors"""
        t=reps[s]; P={}
        for al in product(*[range(k+1) for k in v]):
            w=1
            for k,a in zip(v,al): w*=comb(k,a)
            best=max([(F(0),0,0)]+[(a-t*(k-a),a,k-a) for k,a in zip(v,al)]); _,a,b=best; A=sum(al)
            P[(A-a,M-A-b,a,b)]=P.get((A-a,M-A-b,a,b),0)+w
        R={}
        for (i,j,k,l),w in P.items():
            for x in range(j+1):
                for y in range(l+1): e=(i+x,k+y); R[e]=R.get(e,0)+w*comb(j,x)*comb(l,y)*(-1)**(x+y)
        return R
    n=M-1; idx=[(i,j,n-i-j) for i in range(n+1) for j in range(n+1-i)]
    @lru_cache(None)
    def quot(s,c,w):
        D=dict(poly(c,s))
        for e,x in poly(w,s).items(): D[e]=D.get(e,0)-x
        # total degree <=M; divide by (d-f): D = (d-f) G ; process by powers of d from the top
        G={}; D={e:x for e,x in D.items() if x}
        while D:
            i,j=max(D,key=lambda e:(e[1],e[0])); x=D.pop((i,j)); assert j>0,"not divisible by d-f"
            G[i,j-1]=G.get((i,j-1),0)+x
            y=D.get((i+1,j-1),0)+x
            if y: D[i+1,j-1]=y
            else: D.pop((i+1,j-1),None)
        assert all(i+j<=n for i,j in G)
        return G
    fact=[factorial(i) for i in range(n+1)]
    @lru_cache(None)
    def root(s,c,w):
        # vertices A=(0,0),B=(0,1),C=(1,1): f=C, d=B+C in barycentric coords; Bernstein coeff scaled by n!
        G=quot(s,c,w); H={}
        for (i,j),x in G.items():      # f^i d^j = C^i (B+C)^j (A+B+C)^(n-i-j)
            for p in range(j+1):       # C^(i+p) B^(j-p)
                q=n-i-j
                for a in range(q+1):
                    for b in range(q-a+1):
                        e=(a,b+j-p,q-a-b+i+p); H[e]=H.get(e,0)+x*comb(j,p)*comb(q,a)*comb(q-a,b)
        return {(i,j,k):H.get((i,j,k),0)*fact[i]*fact[j]*fact[k] for i,j,k in idx}
    def split(B,edge):
        """bisect the edge (p,q); returns coefficient tables (scaled by 2^n) of the halves: first keeps p, second keeps q"""
        p,q=edge; o=3-p-q; L={};R={}
        for z in range(n+1):
            m=n-z; row=[]
            for i in range(m+1):
                e=[0,0,0]; e[o]=z; e[q]=i; e[p]=m-i; row.append(B[tuple(e)])
            left=[];right=[];r=row
            for lev in range(m+1):
                left.append(r[0]<<(n-lev)); right.append(r[-1]<<(n-lev)); r=[x+y for x,y in zip(r,r[1:])]
            for i in range(m+1):
                e=[0,0,0]; e[o]=z; e[p]=m-i; e[q]=i; L[tuple(e)]=left[i]
                e=[0,0,0]; e[o]=z; e[p]=i; e[q]=m-i; R[tuple(e)]=right[i]
        return L,R
    def tcmp(f,d,q):  # sign(t-q), monotone closure
        a,b=q.numerator,q.denominator
        if f==d: x,y=f*b,a*(1-f)
        else: x,y=f**a*(1-f)**b,d**a*(1-d)**b
        return (x>y)-(x<y)
    stat=[0,0,0]
    # each pending item: (s,w) -> dict c->table , lazily
    def visit(T,todo,depth):
        stat[0]+=1; stat[2]=max(stat[2],depth); assert depth<60
        f0=min(v[0] for v in T); f1=max(v[0] for v in T); d0=min(v[1] for v in T); d1=max(v[1] for v in T)
        lo,hi=0,nc-1
        for i,q in enumerate(thr):
            if f0>0 and tcmp(f0,d0,q)>=0: lo=i+1
            if d1<1 and tcmp(f1,d1,q)<=0: hi=min(hi,i)
        lo=min(lo,hi); rest={}
        for (s,w),tabs in todo.items():
            if not lo<=s<=hi: continue
            if any(min(t.values())>=0 for t in tabs.values()): stat[1]+=1; continue
            rest[s,w]={c:t for c,t in tabs.items() if max(t.values())>0}
            assert rest[s,w],"negative everywhere"
        if not rest: return
        e=max(((0,1),(1,2),(0,2)),key=lambda e:(T[e[0]][0]-T[e[1]][0])**2+(T[e[0]][1]-T[e[1]][1])**2)
        p,q=e; m=tuple((x+y)/2 for x,y in zip(T[p],T[q])); S=({},{})
        for k,tabs in rest.items():
            S[0][k]={};S[1][k]={}
            for c,t in tabs.items(): S[0][k][c],S[1][k][c]=split(t,e)
        T0=list(T);T0[q]=m;T1=list(T);T1[p]=m
        del rest,todo
        visit(T0,S[0],depth+1); visit(T1,S[1],depth+1)
    todo={(s,w):{c:root(s,c,w) for c in chain} for s in range(nc) for w in W}
    visit([(F(0),F(0)),(F(0),F(1)),(F(1),F(1))],todo,0)
    print(f"M={M}: PROVED. {len(W)} placements outside the chain, {nc} cells, {stat[0]} triangles, {stat[1]} inequalities, depth {stat[2]}",flush=True)
sys.setrecursionlimit(10000)
for M in map(int,sys.argv[1:] or (5,6,7,8)): run(M)
