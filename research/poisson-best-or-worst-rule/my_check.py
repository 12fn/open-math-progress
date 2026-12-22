# Independent check: brute-force payoffs over permutations, then the optimal skip count for Poisson means 1..400,
# and an optimal-stopping recursion over all rules (not only skip rules).
from fractions import Fraction as F
from itertools import permutations
from mpmath import mp, mpf, exp, factorial
mp.dps=60
def win(p,r):
    n=len(p)
    for j in range(r,n):
        if all(p[j]>x for x in p[:j]) or all(p[j]<x for x in p[:j]): return p[j] in (0,n-1)
    return False
def pay(n,r):
    if r>=n: return F(0)
    if n==1: return F(1)
    if r<=1: return F(2,n)
    return F(2*r*(n-r),n*(n-1))
for n in range(1,8):
    P=list(permutations(range(n)))
    for r in range(n+1): assert F(sum(win(p,r) for p in P),len(P))==pay(n,r)
rule=lambda m: 0 if m<=4 else ((m-1)//2 if m<=15 else m//2-1)
bad=[]
for m in range(1,401):
    N=int(m+30*m**.5+60); pr=[exp(-m)*mpf(m)**n/factorial(n) for n in range(N+1)]
    A=[mpf(0)]*(N+2); B=[mpf(0)]*(N+2)   # tails of p/n/(n-1), p/(n-1)
    for n in range(N,1,-1):
        A[n]=A[n+1]+pr[n]/(n*(n-1)); B[n]=B[n+1]+pr[n]/(n-1)
    v=[pr[1]+2*sum(pr[n]/n for n in range(2,N+1)), 2*sum(pr[n]/n for n in range(2,N+1))]
    v+=[2*r*(B[r+1]-r*A[r+1]) for r in range(2,m+40)]
    s=sorted(range(len(v)),key=lambda r:-v[r])
    assert s[0]==rule(m) and v[s[0]]>v[s[1]],(m,s[:2])
    if m>1 and s[0]!=m//2-1: bad.append(m)
    if m<=60:
        # W[j]: value (weighted by P(N>=j)) just before arrival j is seen
        S=lambda j: pr[1]+2*sum(pr[n]/n for n in range(2,N+1)) if j==1 else 2*j*0+sum(pr[n]*mpf(j)/n for n in range(j,N+1))
        W=mpf(0)
        for j in range(N,0,-1):
            q=mpf(1) if j==1 else mpf(2)/j
            W=(q*max(S(j),W)+(1-q)*W)
        assert abs(W-v[s[0]])<mpf(10)**-20,(m,W,v[s[0]])
print("ok; exceptions to floor(m/2)-1 for 2<=m<=400:",bad)
