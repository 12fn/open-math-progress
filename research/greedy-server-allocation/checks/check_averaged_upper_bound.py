"""The upper bound 3000/3169 in Theorem L (proof.md, section 14): the inequalities of (iii) at sample points in exact fractions, and
greedy itself on the averaged rate, server by server, in floating point. A test; the proof is on paper."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from fractions import Fraction as Q
from math import factorial
def L(c,y):   # from the stationary law of M/M/c: weights y^n/prod min(k,c), geometric tail summed in closed form
    w=[y**n/Q(factorial(n)) if isinstance(y,Q) else y**n/factorial(n) for n in range(c+1)]; q=y/c
    Z=sum(w[:c])+w[c]/(1-q); return (sum(n*w[n] for n in range(c))+w[c]*(c/(1-q)+q/(1-q)**2))/Z
D=lambda c,y: L(c,y)-L(c+1,y)
a,b=Q(3169,1000),Q(1301,625)
for h in range(1,300):
    u=Q(h,100); assert L(3,u)-u==u**4/((3-u)*(6+4*u+u*u))
u=a/b; assert L(3,u)-u<Q(26,100)
for h in range(1,200):
    y=Q(h,200); assert D(1,y)>y*y and D(3,u*y)<Q(26,100)*y*y
af,bf=float(a),float(b); res=[]
for k in (1,4,20,100,300):
    nu=L(3,af*.7422)+1.2*L(2,bf*.7422); N=int(5*k*nu); C=1+20*k+18*k
    n={('l',1):1,('A',1):5*k,('B',1):6*k}; r={'l':1.,'A':af,'B':bf}
    def rate(n):
        lo,hi=0.,min(c/r[x] for (x,c),m in n.items() if m)*(1-1e-15)
        for _ in range(70):
            t=(lo+hi)/2
            if sum(m*L(c,r[x]*t) for (x,c),m in n.items() if m)<N: lo=t
            else: hi=t
        return lo
    def up(n,x,c): v=dict(n); v[x,c]-=1; v[x,c+1]=v.get((x,c+1),0)+1; return {q:m for q,m in v.items() if m}
    for _ in range(C-1-11*k): n=max((up(n,x,c) for (x,c) in n),key=rate)
    assert any(x=='A' and c<=3 for x,c in n)
    g=rate(n); o=rate({('l',1):1,('A',4):5*k,('B',3):6*k}); assert 0<g<3/af and 0<o<1; res.append(g/o); print("k",k,"greedy ends",n,"ratio",round(g/o,5))
assert res==sorted(res,reverse=True) and res[-1]>3000/3169-1e-9
assert [f"{x:.4f}" for x in res]==["0.9708","0.9643","0.9586","0.9533","0.9508"],res
print("CHECK PASSED")
