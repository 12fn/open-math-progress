"""Lemma 1 and the N-fold chain of Theorem A in exact fractions. f and g are step functions; F/G is monotone on each piece, so
the rises and falls are read exactly off the values at the breakpoints.
Written by the referee session; the assertions were added for this page."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("this program takes no arguments")
import random, sys
from fractions import Fraction as Fr
rnd = random.Random(20261223)
def pat(v):
    s=[]
    for a,b in zip(v,v[1:]):
        if a!=b:
            d = 1 if b>a else -1
            if not s or s[-1]!=d: s.append(d)
    return s
T=lambda s: max(len(s)-1,0)
def one(k, G0=0, F0=0):
    f=[Fr(rnd.randint(-9,9)) for _ in range(k)]
    g=[Fr(rnd.randint(1,9)) for _ in range(k)]
    if rnd.random()<.5: f=[a*b for a,b in zip(f,g)]          # ties in rho more likely
    w=[Fr(rnd.randint(1,9),rnd.randint(1,5)) for _ in range(k)]
    rho=[a/b for a,b in zip(f,g)]
    F,G=Fr(F0),Fr(G0); q=[(F/G) if G0 else rho[0]]
    for a,b,h in zip(f,g,w):
        F+=a*h; G+=b*h; q.append(F/G)
    return pat(rho),pat(q)
bad=badsign=0; tight=0; N=300000
for _ in range(N):
    r,q=one(rnd.randint(1,9))
    bad+= T(q)>T(r)
    # signed version: rises(F/G)<=rises(rho), falls<=falls
    badsign+= q.count(1)>r.count(1) or q.count(-1)>r.count(-1)
    tight+= T(q)==T(r)
print('Lemma 1: trials',N,'T violations',bad,'signed violations',badsign,'equality',tight)
v=0
for _ in range(50000):
    r,q=one(rnd.randint(1,7),G0=rnd.randint(1,5),F0=rnd.randint(-5,5)); v+=T(q)>T(r)
print('with constants of integration (outside the Lemma, G(c)>0): T(F/G)>T(f/g) in',v,'of 50000')
# second pass on Theorem A chain: atoms P (signed), Q; exact f_N/g_N on a fine rational grid (lower bound for T)
from math import comb
b2=0;eq=0;M=4000
for _ in range(M):
    n=rnd.randint(1,5); xs=sorted(rnd.sample(range(0,30),n)); c=xs[0]
    q={x:rnd.randint(1,9) for x in xs}; p={x:rnd.randint(-9,9) for x in xs}
    if rnd.random()<.5 and n>1:
        x=rnd.choice(xs[1:]); q[x]=0
    P=lambda y:sum(v for x,v in p.items() if x<=y); Q=lambda y:sum(v for x,v in q.items() if x<=y)
    r=pat([Fr(P(x),Q(x)) for x in xs])
    N_=rnd.randint(1,12)
    ys=sorted(set([c+Fr(k,4) for k in range(1,200)]+[Fr(60+k*k) for k in range(1,60)]))
    f=[sum(v*(y-x)**N_ for x,v in p.items() if x<=y)/sum(v*(y-x)**N_ for x,v in q.items() if x<=y) for y in ys]
    s=pat(f); b2+=s.count(1)>r.count(1) or s.count(-1)>r.count(-1); eq+=s==r
print('N-fold chain: trials',M,'signed violations',b2,'same pattern',eq)
assert bad == 0 and badsign == 0 and tight == 212882, "Lemma 1"
assert v == 20906, "without G(c) = 0 the Lemma fails: the count changed"
assert b2 == 0 and eq == 3142, "chain of Theorem A"
print("referee_lemma1: PASSED")
