"""Floating-point check with scipy's matrix exponential (no proof uses it): the example with three sites, fast added bonds,
samples of small sinusoidal modulation, no gain with two sites, and the bound by shorter lines"""
import sys
if not __debug__:raise SystemExit('do not run with -O: it switches the checks off')
if len(sys.argv)>1 and __name__=='__main__':raise SystemExit('unknown argument')
import numpy as np
from check_ext_core import gen,cur,av
X=((.95,15,.05,1),(.05,15,.95,1));g3=cur([(x,.2) for x in X])-av([(x,.2) for x in X]);print('L3 gap',g3);assert abs(g3-.000113145847764)<1e-10;n1=n2=n3=0
for L in range(4,8):
    for Lam in (100,1000,3e4):
        ph=[(x+(Lam,)*(L-3),.2) for x in X];g=cur(ph)-av(ph);print(L,Lam,g);assert abs(g/g3-1)<1e-3,'fast added bonds';n1+=1
assert n1==12
# small amplitude: r=(1,20,1,2), v=(1,0,-1,0), w=50 : (J_per-J)/eps^2 -> 1.050666e-4 (trapezoid in 400 midpoint steps)
for eps in (.3,.1):
    n=400;T=2*np.pi/50;ph=[((1+eps*np.cos(2*np.pi*(k+.5)/n),20,1-eps*np.cos(2*np.pi*(k+.5)/n),2),T/n) for k in range(n)]
    c=(cur(ph)-1780/3159)/eps**2;print('eps',eps,c);assert abs(c/1.050666e-4-1)<1e-4;n2+=1
rng=np.random.default_rng(3);worst=-1;ws=-1
for _ in range(3000):
    K=rng.integers(2,5);ph=[(tuple(np.exp(rng.uniform(-4,4,3))),np.exp(rng.uniform(-3,2))) for _ in range(K)];g=cur(ph)/av(ph)-1;assert g<1e-9,'two sites';worst=max(worst,g);n3+=1
print('L=2 max ratio-1',worst);assert worst>-1e-3 and n2==2 and n3==3000
for _ in range(500):
    ph=[(tuple(np.exp(rng.uniform(-3,3,4))),np.exp(rng.uniform(-3,2))) for _ in range(3)];J=cur(ph)
    m=min(av([(r[:3],t) for r,t in ph]),av([(r[1:],t) for r,t in ph]));ws=max(ws,J/m);assert J<=m*(1+1e-9) and J<4/3*av(ph);n3+=1
assert n3==3500 and ws>.9;print('L=3 J_per/min J2(av) max',ws);print('CHECK PASSED')
