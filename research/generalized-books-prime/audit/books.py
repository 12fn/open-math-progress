# Referee check of generalized books S_n x P_m, from the definition. Reads only the rows files.
from math import gcd, prod
import sys
W='../rows%d'
primes=[2,3,5,7,11,13]
def rowok(a,x,m):   # row labels a+x_i, centre i, consecutive path edges
    y=[a+t for t in x]
    return all(gcd(i+1,y[i])==1 for i in range(m)) and all(gcd(y[i],y[i+1])==1 for i in range(m-1))
def full(m,n,choose):
    """explicit graph K_{1,n} x P_m, vertex (s,i), s=0 centre; explicit edge test"""
    lab={(0,i):i for i in range(1,m+1)}
    for r in range(1,n+1):
        for i,t in enumerate(choose(r),1): lab[r,i]=m*r+t
    assert sorted(lab.values())==list(range(1,m*(n+1)+1))
    E=0
    for (s,i),v in lab.items():
        if i<m:
            assert gcd(v,lab[s,i+1])==1;E+=1
        if s:
            assert gcd(v,lab[0,i])==1;E+=1
    assert E==(n+1)*(m-1)+n*m
    return E
for m in range(8,17):
    R=[tuple(map(int,l.split())) for l in open(W%m) if l.strip()]
    assert all(sorted(x)==list(range(1,m+1)) for x in R) and len(set(R))==len(R)
    L=prod(p for p in primes if p<=m and m%p);rad=prod(p for p in primes if p<=m);assert (m*L)%rad==0
    good={};unc=0
    for r in range(1,L+1):
        g=[x for x in R if rowok(m*r,x,m)]
        if not g: unc+=1
        else: good[r%L]=g[0]
        # the periodicity claim itself, order by order, on the next period
        if r<=min(L,400): assert [rowok(m*(r+L),x,m) for x in R]==[rowok(m*r,x,m) for x in R]
    used=len(set(good.values()))
    n=L+min(L,500)+3
    E=full(m,n,lambda r:good[r%L]) if not unc else None
    E1=[full(m,k,lambda r:good[r%L]) for k in range(1,8)] if not unc else None
    # is every order needed?
    print('m',m,'orders',len(R),'period',L,'uncovered residues',unc,'| full graph n =',n,'edges',E,'and n=1..7 ok',E1 is not None,flush=True)
# the four lines of the text for m=12, and the table
F=[(2,3,4,5,6,7,8,9,10,1,12,11),(6,7,10,9,8,5,12,11,2,3,4,1),(12,11,2,3,4,5,6,7,8,9,10,1),(12,11,8,9,10,1,2,3,4,5,6,7)]
assert set(F)=={tuple(map(int,l.split())) for l in open(W%12) if l.strip()}
for x in F:
    forb={p:set() for p in (2,3,5,7,11)}
    for p in forb:
        for i in range(1,13):
            if i%p==0: forb[p].add(x[i-1]%p)
            if i<12 and (x[i-1]-x[i])%p==0: forb[p].add(x[i-1]%p)
    # direct meaning of the table: line fails in row r iff -12r mod p is in forb[p] for some p
    for r in range(1,3*385+1):
        assert rowok(12*r,x,12)==(not any((-12*r)%p in forb[p] for p in forb))
    print(x,forb)
