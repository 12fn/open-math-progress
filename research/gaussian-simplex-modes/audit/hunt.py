# dense-start hunt for q+2 modes
import numpy as np
from lib import *
import lib
rng=np.random.default_rng(77); mx={}; diff=0;n=0
for q in range(3,10):
    for rep in range(25):
        w=np.exp(rng.normal(size=q)*10**rng.uniform(-6,-1.3)); w/=w.max(); I=info(w)
        D=max(d for d in I['D'] if d is not None); U=I['U'] or I['C']
        for B in ([D+(U-D)*x for x in (1e-3,.5,.999)] if U>D else [I['C']*(1-1e-4),I['C']*(1+1e-4),D+1e-4]):
            c,_=count(w,B); m,und,*_=modes(w,B,rng,n=2000); n+=1; mx[q]=max(mx.get(q,0),m-q); diff+=(m!=c)
print('cases',n,'modes minus q, max',mx,'mismatch',diff)
