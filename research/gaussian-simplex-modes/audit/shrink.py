import numpy as np
from lib import *
rng=np.random.default_rng(3); viol=0;n=0;chk=0;mm=[]
def iv(w):
    I=info(w); 
    if I['U'] is None: return None
    l=int(np.argmin(w)); D=I['D'][l]; assert D is not None
    assert all(d is None or d<=D+1e-11 for d in I['D'])
    return (D,I['U']) if D<I['U']-1e-12 else None
for trial in range(400):
    q=int(rng.integers(3,10)); d=rng.exponential(size=q); d-=d.min()
    if trial%3==0: d[rng.permutation(q)[:rng.integers(2,q+1)]]=0
    if d.max()==0: continue
    d/=d.max(); prev=iv(np.ones(q)); empt=False
    for lam in np.concatenate([10.**np.arange(-6,-1.5,.5),np.arange(.05,3,.05)]):
        w=np.exp(-lam*d); cur=iv(w); n+=1
        if cur is None: empt=True; continue
        if empt: viol+=1; print('reopened',q,d,lam)
        if not(cur[0]>prev[0]-1e-13 and cur[1]<prev[1]+1e-13): viol+=1; print('not nested',q,lam,prev,cur)
        prev=cur
        if rng.random()<.02 and cur[1]-cur[0]>1e-3:
            e=1e-4
            for B,exp in ((cur[0]+e,1),(cur[1]-e,1),(cur[0]-e,0),(cur[1]+e,0)):
                m=modes(w,B,rng,n=300)[0]; chk+=1
                if (m==q+1)!=bool(exp): m=modes(w,B,rng,n=4000)[0]
                if (m==q+1)!=bool(exp): mm.append((q,lam,B,m,exp))
print('steps',n,'violations',viol,'spatial endpoint checks',chk,'mismatch',mm)
