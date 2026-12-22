# all critical points of f by Newton/fsolve from many starts, spatial formulation
import numpy as np
from lib import *
rng=np.random.default_rng(8)
def crit(w,B,n,tol=1e-6):
    q=len(w); mu=simplex(q,B,rng); lw=np.log(w); P=[]
    for r in range(n):
        k=rng.integers(1,q+1); S=rng.permutation(q)[:k]; a=np.zeros(q); a[S]=rng.dirichlet(np.full(k,5.)) ; P.append(.98*a+.02/q if r%2 else a)
    P=np.vstack([np.array(P),rng.dirichlet(np.ones(q),n)]); u=P@mu
    for _ in range(200):    # Levenberg on |grad log f|^2
        f,g,H=fgh(u,mu,lw); l,V=np.linalg.eigh(H); c=np.einsum('nab,na->nb',V,g)
        st=-np.einsum('nab,nb->na',V,c*l/(l*l+1e-14)); nr=np.linalg.norm(st,axis=1); st*=np.minimum(1,.5/np.maximum(nr,1e-300))[:,None]
        a=np.ones(len(u)); G=np.linalg.norm(g,axis=1)
        for _ in range(25):
            G2=np.linalg.norm(fgh(u+a[:,None]*st,mu,lw)[1],axis=1); bad=G2>G
            if not bad.any(): break
            a[bad]*=.5
        a[bad]=0; u=u+a[:,None]*st
    f,g,H=fgh(u,mu,lw); ok=np.linalg.norm(g,axis=1)<1e-10; reps=[];idx=[]
    for x,h in zip(u[ok],H[ok]):
        if all(np.linalg.norm(x-y)>tol for y in reps): reps.append(x); idx.append(int((np.linalg.eigvalsh(h)>0).sum()))
    return len(reps),np.bincount(idx).tolist()
for q in (3,4,5,6):
    for rep in range(3):
        w=np.exp(rng.normal(size=q)*[.05,.5,1.5][rep])
        for B in (3*q+15.,60.): print('narrow q',q,'B',B,'w',np.round(w,3).tolist(),'crit',*crit(w,B,[0,0,0,300,600,1500,3000][q]),'expect',2**q-1,flush=True)
mx={}
for q in (3,4,5):
    for rep in range(60):
        w=np.exp(rng.normal(size=q)*10**rng.uniform(-3,0)); B=rng.uniform(1,q+2.); c,i=crit(w,B,300); mx[q]=max(mx.get(q,0),c)
print('intermediate widths, max number of critical points',mx)
