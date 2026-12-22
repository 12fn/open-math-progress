"""Audit of the adjustable-rule remark in ESCALATION.md and of its open question."""
import sys; sys.dont_write_bytecode=True
import numpy as np
from fractions import Fraction as F
from recompute import cov_float, cov_forward, ldl_psd
rng=np.random.default_rng(1)
def lam(prof,n):
    f=lambda k: prof[min(k,len(prof))-1] if k>0 else 0.5
    return np.linalg.eigvalsh(cov_float(n,f))[-1]
def c(prof):
    P=[.5]+list(prof)+[prof[-1]]
    return min(P[k]*(P[k]-P[k-1])-(1-P[k])*(P[k+1]-P[k]) for k in range(1,len(prof)+1))
worst=-9; nn=0
for _ in range(4000):
    L=rng.integers(1,7); M=rng.random()
    x=.5+rng.random(L)*M/2
    if rng.random()<.7: x=np.sort(x)
    if c(x)<0: continue
    nn+=1; worst=max(worst,lam(x,14)-2*max(x))
print('sufficient condition: profiles tested',nn,'max(lambda-2 max p)=',worst)
best=(-9,)
for _ in range(6000):
    L=rng.integers(2,6); x=np.sort(.5+rng.random(L)/2)
    if rng.random()<.5: x[-1]=1.
    if rng.random()<.4: x[0]=.5
    v=lam(x,16)-2*x[-1]
    if v>best[0]: best=(v,x)
print('monotone profiles, largest excess over 2 max p:',best)
for prof in ([.5,1.],[.5,.75],[.5,.5,1.],[.6,1.],[.5,.9],[.5,.5,.5,1.]):
    print(prof,[round(lam(prof,n)/(2*prof[-1]),5) for n in (3,4,6,10,20,60,120)])
