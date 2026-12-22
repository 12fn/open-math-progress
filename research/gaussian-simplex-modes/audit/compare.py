import numpy as np,time,sys
from lib import *
rng=np.random.default_rng(11); t0=time.time()
from collections import Counter
tot=Counter();bad=[];mx={}
def wts(q,kind):
    if kind=='near': return np.exp(rng.normal(size=q)*10**rng.uniform(-5,-1))
    if kind=='tied':
        w=np.exp(-rng.exponential(10**rng.uniform(-3,0.3),size=q)); k=rng.integers(2,q+1); w[rng.permutation(q)[:k]]=1.; return w
    if kind=='wild': return np.exp(-rng.uniform(0,12,size=q))
    if kind=='onebig': w=np.exp(rng.normal(size=q)*1e-3);w[0]*=np.exp(10**rng.uniform(-4,1)); return w
    if kind=='onesmall': w=np.exp(rng.normal(size=q)*1e-3);w[0]*=np.exp(-10**rng.uniform(-4,1)); return w
    if kind=='dirich': return rng.dirichlet(np.ones(q))+1e-9
N=int(sys.argv[1])
for q in range(3,10):
  for kind in ['near','tied','wild','onebig','onesmall','dirich']:
    for rep in range(N):
        w=wts(q,kind); w=w/w.max(); I=info(w)
        th=[x for x in [I['C'],I['U']]+I['D'] if x is not None]
        for mode in range(3):
            if mode==0: B=rng.uniform(.5,1.3*q+3)
            elif mode==1: B=th[rng.integers(len(th))]*(1+rng.choice([-1,1])*10**rng.uniform(-5,-2))
            else:
                D=max(d for d in I['D'] if d is not None) if any(d is not None for d in I['D']) else 1.; U=I['U'] or I['C']; B=D+(U-D)*rng.uniform(0,1) if U>D else rng.uniform(1,q+1)
            c,_=count(w,B); m,und,reps,mu,l=modes(w,B,rng)
            if m!=c: m,und,reps,mu,l=modes(w,B,rng,n=3000)
            tot[(q,kind,'ok' if m==c else 'diff')]+=1; mx[q]=max(mx.get(q,0),m); tot['q+1']+= c==q+1
            if m!=c: bad.append((q,kind,mode,c,m,und,float(B),min(abs(B-x)/B for x in th),w.tolist()))
            if m>q+1: print('VIOLATION',q,w,B)
  print(q,'max modes',mx[q],'mismatches so far',len(bad),'cases',sum(v for k,v in tot.items() if k!='q+1'),'q+1 cases',tot['q+1'],round(time.time()-t0),'s',flush=True)
for b in bad: print(b)
