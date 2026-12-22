# Referee: random integer skew polygons. Predicted bad integers (divisors of contents) vs brute force from the definition.
import random,itertools,sys
from math import gcd
from sympy import Matrix
def cr(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
Z=(0,0,0)
def meet(p,d,q,e):  # lines p+Rd, q+Re share a point
    n=cr(d,e); w=sub(q,p)
    return dot(n,w)==0 if n!=Z else cr(d,w)==Z
def lattice_basis(vs):  # integer row reduction (own HNF)
    vs=[list(v) for v in vs if any(v)]; B=[]; m=len(vs[0]) if vs else 0
    for c in range(m):
        while True:
            nz=[v for v in vs if v[c]]
            if len(nz)<=1: break
            a=min(nz,key=lambda v:abs(v[c]))
            for v in vs:
                if v is not a and v[c]:
                    t=v[c]//a[c]
                    for k in range(m): v[k]-=t*a[k]
        if nz: B.append(nz[0]); vs=[v for v in vs if v is not nz[0] and any(v)]
    return B
def content(u,gens):
    B=lattice_basis(gens); r=list(u); cs=[]
    for b in B:
        c=next(i for i,x in enumerate(b) if x); assert r[c]%b[c]==0; t=r[c]//b[c]; cs.append(t); r=[x-t*y for x,y in zip(r,b)]
    assert not any(r); return gcd(*cs)
def analyse(P):
    n=len(P); d=[sub(P[(i+1)%n],P[i]) for i in range(n)]
    if any(x==Z for x in d): return None
    if Matrix([list(x) for x in d]).rank()<3: return None
    for i in range(n):
        for j in range(i):
            if cr(d[i],d[j])==Z and dot(d[i],d[i])!=dot(d[j],d[j]): return None
    pairs=[(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
    if any(meet(P[i],d[i],P[j],d[j]) for i,j in pairs): return None
    ms={}
    for i,j in pairs:
        N=cr(d[i],d[j]); w=sub(P[j],P[i])
        if N!=Z: ms[i,j]=content((dot(N,w),),[(dot(N,x),) for x in d])
        else: ms[i,j]=content(cr(d[i],w),[cr(d[i],x) for x in d])
    return d,pairs,ms
def brute(P,d,pairs,k,R):
    """any forbidden meeting of two DISTINCT lines over all g=sum c_s d_s, |c_s|<=R (difference of the two translations)"""
    n=len(P); G=set()
    for c in itertools.product(range(-R,R+1),repeat=n):
        G.add(tuple(sum(a*x[t] for a,x in zip(c,d)) for t in range(3)))
    for i,j in [(i,j) for i in range(n) for j in range(n) if i!=j and (i-j)%n not in(1,n-1)]:
        for g in G:
            q=tuple(a+k*b for a,b in zip(P[j],g))
            if cr(d[i],d[j])!=Z and meet(P[i],d[i],q,d[j]): return (i,j,g)
    return None
if __name__=='__main__':
    random.seed(int(sys.argv[1])); from collections import Counter
    stat=Counter(); par=0; done=0; badpar=0
    while done<int(sys.argv[2]):
        n=random.choice([4,5,5,6,6]); r=random.choice([1,2,3,4])
        P=[tuple(random.randint(0,r) for _ in range(3)) for _ in range(n)]
        a=analyse(P)
        if not a: continue
        d,pairs,ms=a; hp=[p for p in pairs if cr(d[p[0]],d[p[1]])==Z]
        M=max(ms.values()); 
        if M==1 and random.random()<.7: continue
        done+=1; par+=bool(hp)
        R={4:4,5:3,6:2}[n]
        for k in range(2,min(M,14)+3):
            pred=any(m%k==0 for m in ms.values()); w=brute(P,d,pairs,k,R)
            if w and not pred: print('CONTRADICTION',P,k,w); sys.exit()
            stat[(pred,bool(w))]+=1
            # bad only through a parallel pair?
            if pred and all(m%k for p,m in ms.items() if p not in hp): badpar+=1; stat['parallel-only',bool(w)]+=1
    print('polygons',done,'with parallel nonconsecutive pair',par,'(predicted bad, witness found):',dict(stat))
