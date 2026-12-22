"""refine the 26->22 step of the paper's n=4 example along the last spoke"""
import numpy as np
src=open('t4.py').read().split('for n,(pts,d,l) in T.items()')[0]; exec(src)
pts,d,l=T[4];C=[(complex(x,y),complex(x,-y)) for x,y in pts];t=[x*x+0j for x in l]
def f(q):
    r=[x*x+0j for x in d]; r[-1]=(d[-1]*(1+2.6*q))**2+0j
    S=solve(4,cyc(4),C,r,t,seed=2); return real(S['sols'],C,r) if S['distinct']==28 else None
g=np.linspace(0,1,700); k=[f(q) for q in g[:120]]
i=next(i for i,v in enumerate(k) if v==22); a=max(j for j in range(i) if k[j]==26)
print('bracket',g[a],g[i]); prev=None
for q in np.linspace(g[a],g[i],400):
    v=f(q)
    if v!=prev: print(q,v); prev=v
