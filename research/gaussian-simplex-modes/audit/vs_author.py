import sys,importlib.util,numpy as np
from lib import *
sp=importlib.util.spec_from_file_location('a','../scalar.py'); a=importlib.util.module_from_spec(sp); sp.loader.exec_module(a)
rng=np.random.default_rng(4); n=bad=0; w0=0
for r in range(6000):
    q=int(rng.integers(3,12)); w=np.exp(-rng.exponential(10**rng.uniform(-3,1),size=q)); 
    if r%3==0: w[rng.permutation(q)[:rng.integers(1,q+1)]]=1.
    w/=w.max(); I=info(w); th=[x for x in [I['C'],I['U']]+I['D'] if x is not None]
    B=th[rng.integers(len(th))]*(1+rng.choice([-1,1])*10**rng.uniform(-8,-1)) if r%2 else rng.uniform(.3,q+3)
    try: p,win=a.solve(list(w),float(B))
    except Exception as e: print('EXC',repr(e),w.tolist(),B); bad+=1; continue
    c,_=count(w,B); n+=1
    if len(p)!=c: bad+=1; print('DIFF',q,k:=I['k'],len(p),c,B,min(abs(B-x)/B for x in th),w.tolist()) if bad<8 else 0
print('compared',n,'bad',bad)
