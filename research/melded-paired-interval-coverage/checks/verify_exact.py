"""Exact rational checks (Fractions only, no floating point in any decision).
Part A: for every cell (x,m) and every tested (theta,beta), P(K <= K(cell)) <= K(cell), where K is the Dirichlet p-value
        K = P{(1-D)*Gamma(x+1) - D*Gamma(n-m) - (1+D)*Gamma(m-x) >= 0}. This covers every level at once.
Part B: the insertion lemma of proof.md, section 4, on random two-point systems.
Part C: negative controls: weakened p-values must be caught by the same test.
usage: verify_exact.py nmax_A kmax_B"""
import sys, random
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, combinations
from math import comb
nmaxA=int(sys.argv[1]); kmaxB=int(sys.argv[2]); random.seed(1223)

def race(pos,neg):
    """P(sum p_i E_i >= sum q_j E_j), E iid Exp(1), all weights > 0; exact by the memoryless race."""
    pos=tuple(pos); neg=tuple(neg)
    @lru_cache(None)
    def f(i,j):
        if j==len(neg): return F(1)
        if i==len(pos): return F(0)
        p,q=pos[i],neg[j]
        return p/(p+q)*f(i,j+1)+q/(p+q)*f(i+1,j)
    return f(0,0)

def Kcell(D,u,y,z):
    """u gamma-units on +1, y on -1, z on 0"""
    pos=[1-D]*u; neg=[1+D]*y
    if D>0: neg+=[D]*z
    if D<0: pos+=[-D]*z
    if not pos and neg: return F(0)
    return race(pos,neg)

def worst(n,D,thetas,extra,only=None):
    """only: optional filter on K values entering the maximum (the full test uses none)"""
    cells=[(x,m) for m in range(n+1) for x in range(m+1)]
    K={c:Kcell(D,c[0]+extra,c[1]-c[0],n-c[1]) for c in cells}
    order=sorted(cells,key=lambda c:K[c]); w=(F(-9),)
    for th in thetas:
        be=(1+D/th)/2; assert 0<=be<=1
        tot=F(0); i=0
        while i<len(order):
            j=i
            while j<len(order) and K[order[j]]==K[order[i]]:
                x,m=order[j]; tot+=comb(n,m)*th**m*(1-th)**(n-m)*comb(m,x)*be**x*(1-be)**(m-x); j+=1
            ex=tot-K[order[i]]
            if (only is None or only(K[order[i]])) and ex>w[0]: w=(ex,th,order[i],K[order[i]])
            i=j
        assert tot==1
    return w

print("Part A: max over cells of P(K<=K0)-K0, exact; must be <= 0")
bad=0; cnt=0
for n in range(1,nmaxA+1):
    wn=(F(-9),)
    for num in list(range(-9,10)):
        D=F(num,10)
        a=abs(D); th=[a+(1-a)*F(k,12) for k in range(13)]; th=[t for t in th if t>0]
        w=worst(n,D,th,1); cnt+=len(th)*(n+1)*(n+2)//2
        if w[0]>0: bad+=1; print("VIOLATION",n,D,w)
        v=worst(n,D,th[1:-1] if a else th[:-1],1,lambda k:k<1)   # strictly inside, and K<1 (at K=1 the excess is trivially 0)
        if v[0]>wn[0]: wn=v+(D,)
    print(" n",n,"largest excess inside (K<1): ~%.3e"%float(wn[0]),"at theta",wn[1],"cell",wn[2],"Delta",wn[4],flush=True)
print("violations",bad,"comparisons",cnt)

print("Part B: insertion lemma on random systems, all chains")
def K(S,k,g,b):
    return race([F(1)]+[g[i] for i in range(k) if i not in S],[b[i] for i in S])
eq=ne=tested=0
for trial in range(40):
    k=2+trial%(kmaxB-1)
    if trial%2: g=[F(1)]*k
    else: g=sorted([F(random.randint(1,20),20) for _ in range(k)],reverse=True)
    b=[F(random.randint(1,40),random.randint(1,20)) for _ in range(k)]
    memo={}
    def KK(S,kk):
        S=frozenset(S)
        if (S,kk) not in memo: memo[S,kk]=K(S,kk,g,b)
        return memo[S,kk]
    new=k-1; p=g[new]/(g[new]+b[new])
    for perm in permutations(range(k-1)):
        S=[frozenset(perm[:j]) for j in range(k)]
        K0=[KK(s,k-1) for s in S]+[F(0)]; Km=[KK(s,k) for s in S]; Kp=[KK(s|{new},k) for s in S]+[F(0)]
        th=[(K0[j]-Kp[j])/(Km[j]-Kp[j]) for j in range(k)]+[F(0)]
        assert th[0]==1 and all(th[j]>=th[j+1] for j in range(k)), "theta not monotone"
        lam=[th[j]-th[j+1] for j in range(k)]
        # rebuild the mixture from its definition, chain by chain
        mass={}
        for J in range(k):
            C=S[:J+1]+[s|{new} for s in S[J:]]; q=[KK(s,k) for s in C]+[F(0)]
            for i,s in enumerate(C): mass[s]=mass.get(s,F(0))+lam[J]*(q[i]-q[i+1])
        assert sum(mass.values())==1
        for j in range(k):
            nu=K0[j]-K0[j+1]; h=mass[S[j]|{new}]
            assert mass[S[j]]+h==nu, "pair mass"
            assert h>=p*nu, "transport"
            if all(x==1 for x in g): assert h==p*nu, "equality for gamma=1"
            eq+= h==p*nu; ne+= h>p*nu
        tested+=1
print(" chains",tested,"equalities",eq,"strict",ne)

print("Part C: negative controls, max excess with weaker p-values (should be > 0 somewhere)")
for n in (2,4,6):
    r=max((worst(n,D,[abs(D)+(1-abs(D))*F(k,12) for k in range(1,13)],0)+(D,) for D in (F(-1,2),F(-1,5),F(1,5),F(1,2))),key=lambda t:t[0])
    print(" n",n,"no extra unit: excess ~%.4f"%float(r[0]),"at Delta",r[-1])
    assert r[0]>0, "negative control not caught"
if bad: sys.exit("VIOLATIONS FOUND")
