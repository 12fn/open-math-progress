"""Generate a proposed DP certificate. Never imported by the verifier."""
from math import comb, lcm
from fractions import Fraction as F
import json

B = 10**50
S = 10**15

def bracket(f, l=0, h=B):
    while h-l > 1:
        mid = (h+l)//2
        if f(mid) > 0:
            h = mid
        else:
            l = mid
    return F(l,B), F(h,B)

def uniform(m):
    den=lcm(*range(1,m+1))
    def diff(a):
        r=den
        for j in range(1,m+1):
            r=r*a+den//j*(a**j-B**j)
        return r
    return bracket(diff)

def value(n, roots):
    t=F(1,n)
    for m in range(1,n):
        x=sum(roots[m],F())/2
        t+=(1-x**n)/n
        for j in range(1,m+1):
            t+=((1-x**n)/n-(1-x**(n-j))/(n-j))/j
    return (t*S+F(1,2))//1

from gen_spacing import make
N=14
roots=[None]+[uniform(m) for m in range(1,N)]
out=dict(spacing=make(N),iid=dict(
    cuts=[[int(l*B),int(h*B)] for l,h in roots[1:]],
    values=[value(n,roots) for n in range(1,N+1)]))

# J(c)=1. The positive terms beyond this polynomial are tiny near 0.8.
def criterion(a):
    x=F(a,B)
    z=F(1)
    r=-1
    for j in range(1,52):
        z*=x/j
        r+=z/j
    return r
l,h=bracket(criterion)
out['c']=[int(l*B),int(h*B)]
out['limit']=[5801642,5801643]
print(json.dumps(out,indent=1))
