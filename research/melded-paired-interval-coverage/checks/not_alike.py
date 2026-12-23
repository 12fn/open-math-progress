"""Second check of pairs-not-alike.md. Exact rational arithmetic, standard library only.
Shares no code with the referee's programs: the p-value is computed from two negative binomial counts, not from a race.
K_D(x,m) = P(T(2B-1) >= D), with T ~ Beta(m+1, n-m) and B ~ Beta(x+1, m-x).
Part 1: independent pairs, each with its own law, all means >= D (upper limit) or <= D (lower limit, by its own formula).
        P(K_D <= k) <= k must hold at every value k that K_D takes. By Lemma 2 of proof.md this covers every level.
Part 2: the counterexample for the average of the means.
usage: not_alike.py            exit 0 if the statement holds in every case
       not_alike.py --altered  uses the wrong beta law B ~ Beta(x, m-x+1) for the upper limit; must exit 1"""
import random, sys
from fractions import Fraction as F
from math import comb
altered="--altered" in sys.argv; random.seed(20261223)

def nb(r,p,top):
    """[P(N = 0), ..., P(N = top)], N = number of successes before the r-th failure, success probability p"""
    if r==0: return [F(1)]+[F(0)]*top
    return [comb(i+r-1,i)*p**i*(1-p)**r for i in range(top+1)]
def cdf_sum(r1,p1,r2,p2,k):
    """P(N1 + N2 <= k)"""
    if k<0: return F(0)
    a,b=nb(r1,p1,k),nb(r2,p2,k); c=[F(0)]
    for v in b: c.append(c[-1]+v)
    return sum(a[i]*c[k-i+1] for i in range(k+1))
def upper(D,x,m,n):
    """Weights u, y, z of the three gamma variables on the values 1, -1, 0. The event is (1-D)G_u >= (1+D)G_y + D G_z.
    D > 0: the u-th arrival of a Poisson process comes after y phases of mean 1+D and z phases of mean D.
    D < 0: the y-th arrival comes before u phases of mean 1-D and z phases of mean -D have ended."""
    u,y,z=(x,m-x+1,n-m) if altered else (x+1,m-x,n-m)
    if D>=0: return cdf_sum(y,(1+D)/2,z,D,u-1)
    return 1-cdf_sum(u,(1-D)/2,z,-D,y-1)
def lower(D,x,m,n):
    """P(T(2B-1) <= D) with B ~ Beta(x, m-x+1): (1-D)G_x <= (1+D)G_(m-x+1) + D G_(n-m)"""
    u,y,z=x,m-x+1,n-m
    if D>=0: return 1-cdf_sum(y,(1+D)/2,z,D,u-1)
    return cdf_sum(u,(1-D)/2,z,-D,y-1)
def law(D,sign):
    """random law on -1, 0, 1 with mean D, or (one time in three) on the far side of D; returns P(1), P(-1), P(0)"""
    d=D
    if random.random()<1/3: d=D+(sign-D)*F(random.randint(1,9),12)
    c=(1-abs(d))*random.choice([F(0),F(0),F(1),F(1),F(random.randint(1,11),12)])     # mass at 0
    return (1-c+d)/2,(1-c-d)/2,c
def count_law(laws):
    P={(0,0):F(1)}
    for a,b,c in laws:
        Q={}
        for (x,m),v in P.items():
            for s,w in (((x+1,m+1),a),((x,m+1),b),((x,m),c)):
                if w: Q[s]=Q.get(s,F(0))+v*w
        P=Q
    return P
def excess(P,K):
    vals={}
    for s,v in P.items(): vals[K[s]]=vals.get(K[s],F(0))+v
    tot=F(0); best=F(-1)
    for k in sorted(vals): tot+=vals[k]; best=max(best,tot-k)
    assert tot==1
    return best

bad=cases=0; worst=(F(-1),)
for n in range(1,13):
    for D in [F(k,7) for k in range(-6,7)]+[F(random.randint(-99,99),100) for _ in range(5)]:
        for fn,sign in ((upper,1),(lower,-1)):
            K={(x,m):fn(D,x,m,n) for m in range(n+1) for x in range(m+1)}
            for _ in range(8):
                e=excess(count_law([law(D,sign) for _ in range(n)]),K); cases+=1
                if e>0: bad+=1
                if e>worst[0]: worst=(e,n,D,fn.__name__)
print("systems of pairs with different laws:",cases,"violations:",bad)
if bad: print("largest excess ~%.4f at n=%d, D=%s, %s limit"%(float(worst[0]),worst[1],worst[2],worst[3]))
# Part 2: S_1 = 1 and S_2 = 0 always. The outcome is x = m = 1, and the average of the means is 1/2.
if not altered:
    k=upper(F(1,2),1,1,2); assert k==F(3,4)
    print("average of the means, n=2: it lies above the upper limit at every level above",k)
print("STATEMENT REJECTED" if bad else "STATEMENT HOLDS IN ALL CASES")
sys.exit(1 if bad else 0)
