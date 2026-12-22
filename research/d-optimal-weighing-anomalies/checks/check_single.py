"""Exact verifier for additional fixed pairs. Only imports verifier routines."""
from check_small import moment_check,minimum,completions,actual,spectrum
from math import prod
from functools import cache
from pathlib import Path
import json
if not __debug__: raise SystemExit("run without -O and without PYTHONOPTIMIZE")

def vectors(r,t,u,a,cut):
    # Check the PSD inequality by squaring if needed.
    S=144*r-4*a
    rad=10*(11*(12*cut+16*a*a)-S*S)
    def feasible(w):
        gap=132*w-4*a*(132*12*t+S+44*a)
        return gap<=0 or gap*gap<=16*a*a*max(0,rad)
    if rad<0:return
    G=range(-2*a,2*a+1,4)
    def cost(i,x):
        b=u if i<u else 12-u
        return 12*(r*r+minimum(b-1,12-b,r,x-r))-2*x*x
    # Precompute both lower bounds on sums for every suffix, ignoring sorting
    @cache
    def lb(i,k,f):
        if i==12:return 0 if k==0 else 10**10
        return min((x*x if f else cost(i,x))+lb(i+1,k-x,f) for x in G)
    @cache
    def joint(i,k,p):
        if i==12:return 0 if k==0 else 10**10
        return min(cost(i,x)+p*x*x+joint(i+1,k-x,p) for x in G)
    def go(g,k,lim,w):
        i=len(g)
        if lb(i,k,False)>lim or not feasible(w+lb(i,k,True)):return
        if a>=4:
            for p in (2,1):
                # If cap < w + (min(cost+p*sq)-lim)/p, impossible.
                if not feasible(w+(joint(i,k,p)-lim+p-1)//p):return
        if i==12:
            assert k==0
            yield g
            return
        for x in G:
            if i not in (0,u) and x<g[-1]:continue
            yield from go(g+[x],k-x,lim-cost(i,x),w+x*x)
    yield from go([],4*a,cut,0)
    lb.cache_clear()
    joint.cache_clear()

def violation(A,g,a,t):
    m=11*t+A[0][0]
    for mask in range(1,4096):
        I=[i for i in range(12) if mask&(1<<i)]
        norm=sum(A[i][j]+t*(12*(i==j)-1) for i in I for j in I)
        if len(I)%2:norm-=m-a
        if 4*a*norm<sum(g[i] for i in I)**2:return True
    return False

def verify(r,t,C):
    assert 0<len(C)<100 and all(-100000<=x<=100000 for x in C)
    count=0
    moment_check(12,r,t,len(C),None)
    for a,M in enumerate(C):
        moment_check(12,r,t,a,M)
        for u in range(a%2,7,2):
            for g in vectors(r,t,u,a,M):
                for A in completions(12,r,u,g,M):
                    count+=1
                    assert actual(A,t)<=12*prod(12*t+e for e in spectrum(12,r)) or violation(A,g,a,t)
    return count

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('single.json').read_text())
    assert [(r,t) for r,t,C,c in data]==[(1,1),(2,1),(6,1),(10,1),(1,2),(2,2),(6,2),(7,2),(10,2)]
    for r,t,C,c in data:
        res=verify(r,t,C)
        print(11,r,t,res,flush=True)
        assert res==c
