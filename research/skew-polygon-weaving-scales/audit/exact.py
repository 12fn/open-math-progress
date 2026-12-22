# Referee: (a) exact witnesses for every predicted bad k (incl. parallel pairs, via the neighbour argument); 
# (b) stricter reading: every crossing of pattern lines must be a translated vertex (p.260: "The set of intersection points ... is V(P,k)")
import sys,random,itertools
from fractions import Fraction as Fr
from math import gcd,floor,ceil
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from brute import cr,dot,sub,Z,meet,lattice_basis,content,analyse
def solve_int(gens,target):
    """integer c with sum c_s gens_s = target or None"""
    n=len(gens); m=len(target)
    rows=[list(g)+[int(i==j) for j in range(n)] for i,g in enumerate(gens)]
    piv=[];act=rows
    for c in range(m):
        while True:
            nz=[v for v in act if v[c]]
            if len(nz)<=1: break
            a=min(nz,key=lambda v:abs(v[c]))
            for v in act:
                if v is not a and v[c]:
                    t=v[c]//a[c]
                    for k in range(m+n): v[k]-=t*a[k]
        if nz: piv.append((c,nz[0])); act=[v for v in act if v is not nz[0]]
    r=list(target); co=[0]*n
    for c,v in piv:
        if r[c]%v[c]: return None
        t=r[c]//v[c]; r=[x-t*y for x,y in zip(r,v)]; co=[x+t*y for x,y in zip(co,v[m:])]
    return co if not any(r) else None
def witness(P,d,i,j,k):
    N=cr(d[i],d[j]); w=sub(P[j],P[i])
    q=(lambda x:(dot(N,x),)) if N!=Z else (lambda x:cr(d[i],x))
    u=q(w)
    if any(x%k for x in u): return None
    c=solve_int([q(x) for x in d],tuple(x//k for x in u))
    if c is None: return None
    g=tuple(sum(a*x[t] for a,x in zip(c,d)) for t in range(3)); n=len(P)
    q0=tuple(a-k*b for a,b in zip(P[j],g))   # L_j - k g meets L_i
    assert meet(P[i],d[i],q0,d[j])
    if N!=Z: return True
    # coincident lines: move a neighbour h of i that is not a neighbour of j
    hs=[h for h in((i-1)%n,(i+1)%n) if (h-j)%n not in(0,1,n-1)]
    assert hs; h=hs[0]; assert cr(d[h],d[j])!=Z and meet(P[h],d[h],q0,d[j]); return True
def strict_fail_all_k(P,d):
    """(i,N,s) lists: K_s = all real k>1 for which the crossing class s is covered. Returns i for which no k covers every s."""
    n=len(P); B=lattice_basis(d); out=[]
    def co(x): # coordinates in basis of G
        r=[Fr(v) for v in x]; cs=[]
        for b in B:
            c=next(t for t,v in enumerate(b) if v); t=r[c]/b[c]; cs.append(t); r=[a-t*y for a,y in zip(r,b)]
        assert not any(r); return tuple(cs)
    D=[co(x) for x in d]; Q=[co(sub(p,P[0])) for p in P]
    for i in range(n):
        a,b=D[i],D[(i+1)%n]
        # A = {alpha: alpha a + beta b in Z^3}; = (1/N)Z
        c=cr(a,b); gc=gcd(*[int(x) for x in c]); gb=gcd(*[int(x) for x in b]); N=int(gc//gb)
        if N<2: continue
        Ks=[]
        for s in range(1,N):
            K=set()
            for j in range(n):
                w=sub(Q[j],Q[(i+1)%n])
                if w==(0,0,0): 
                    if all((Fr(s,N)*x).denominator==1 for x in a): K=None; break
                    continue
                m=gcd(*[int(x) for x in w])
                for t in range(1,N*m):
                    tau=Fr(t,N*m)
                    if all((tau*x-Fr(s,N)*y).denominator==1 for x,y in zip(w,a)): K.add(1/tau)
            Ks.append(K)
        fin=[K for K in Ks if K is not None]
        if fin: out.append((i,N,sorted(set.intersection(*fin))))
    return out
if __name__=='__main__':
    random.seed(5); done=par=bad=pbad=0
    dirs=[tuple(x) for x in itertools.product((-1,0,1),repeat=3) if any(x)]
    while done<3000:
        n=random.choice([4,5,6,7])
        if random.random()<.5: P=[tuple(random.randint(0,4) for _ in range(3)) for _ in range(n)]
        else:
            sc=random.choice([1,2,3]); P=[(0,0,0)]
            for _ in range(n-1): 
                x=random.choice(dirs); P.append(tuple(a+sc*b for a,b in zip(P[-1],x)))
            if len(set(P))<n: continue
        a=analyse(P)
        if not a: continue
        d,pairs,ms=a; done+=1; par+=any(cr(d[i],d[j])==Z for i,j in pairs)
        for (i,j),m in ms.items():
            for k in range(2,m+3):
                w=witness(P,d,i,j,k); assert bool(w)==(m%k==0),(P,i,j,k,m)
                if w: bad+=1; pbad+=cr(d[i],d[j])==Z
    print('polygons',done,'with parallel nonconsecutive pairs',par,'bad (pair,k) with explicit witness',bad,'of these parallel',pbad)
    # strict reading
    random.seed(2); cnt=tot=0; best=[]
    for _ in range(40000):
        n=random.choice([4,5]); P=[(0,0,0)]+[tuple(random.randint(0,2) for _ in range(3)) for _ in range(n-1)]
        a=analyse(P)
        if not a: continue
        tot+=1; o=strict_fail_all_k(P,a[0]); f=[x for x in o if not x[2]]
        if f: cnt+=1; best.append((n,sum(map(sum,P)),P,max(a[2].values()),f))
    print('strict: polygons',tot,'failing for every real k>1:',cnt); 
    for b in sorted(best,key=lambda b:b[:2])[:5]: print(b)
    q=[b for b in best if b[0]==4]; print('quadrilaterals',len(q),sorted(q,key=lambda b:b[1])[:3])
