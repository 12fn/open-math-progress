# Evidence for the conjecture W(n) = n-1 (floating point, no proof uses it).
# usage: python3 limit_climb.py N SEED RESTARTS      (the logs beside this file: 3 1 20, 4 1 4, 5 1 4)
# seeks 3 windows in the weak-dispersal limit: maximise log( lowest used peak / highest used trough ) of h(x)=lambda_max(xV-L)/x^2 at a COMMON level.
# start (x->0+) counts as a peak of infinite height when sum v>0 and as height h(0+) when sum v=0 (we keep sum v>0). score>0 <=> 3 windows.
import sys
if not __debug__: sys.exit('refusing to run under -O')
import numpy as np
from itertools import combinations
if len(sys.argv)!=4 or not all(a.isdigit() for a in sys.argv[1:]) or not 3<=int(sys.argv[1])<=6 or int(sys.argv[3])<1:
    print('usage: python3 limit_climb.py N SEED RESTARTS  (N from 3 to 6)',file=sys.stderr); sys.exit(64)
n=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); restarts=int(sys.argv[3]); iu=np.triu_indices(n,1); ne=len(iu[0])
X=np.geomspace(1e-4,1e4,500)
def hv(P):                       # P: (B, ne log10 weights, n values v; v_n replaced so that sum v = 10**P[-1])
    B=len(P); w=10**P[:,:ne]; W=np.zeros((B,n,n)); W[:,iu[0],iu[1]]=w; W+=W.transpose(0,2,1); v=P[:,ne:ne+n].copy(); v+=((10**P[:,-1]-v.sum(1))/n)[:,None]
    L=-W; L[:,range(n),range(n)]=W.sum(2); A=X[None,:,None,None]*(v[:,:,None]*np.eye(n))[:,None]-L[:,None]
    h=np.linalg.eigvalsh(A)[...,-1]/X**2; assert np.isfinite(h).all(),'nan or infinity'; return h, w.max(1)
def score(h,wm):
    tol=1e-14*wm/X**2*5; d=np.diff(h); 
    ok=np.abs(d)>tol[1:]; idx=np.where(ok)[0]
    if len(idx)<3: return -9
    s=np.sign(d[idx]); ch=np.where(s[1:]!=s[:-1])[0]; ext=[(idx[j+1],s[j]) for j in ch]      # s=-1 then +1: trough
    H=[h[i] for i,_ in ext]; K=[t for _,t in ext]
    if K and K[0]>0: H=H[1:];K=K[1:]
    m=len(H)
    if m<4: return -5+m*.5
    best=-3
    tr=[i for i in range(m) if K[i]<0]; pk=[i for i in range(m) if K[i]>0]
    for a,b in combinations(pk,2):
        A=min(H[i] for i in tr if i<a); M=min(H[i] for i in tr if a<i<b); lo=max(A,M)
        if lo<=0: lo=1e-12
        best=max(best,np.log(min(H[a],H[b])/lo))
    return best
top=[]
for r in range(restarts):
    B=3000; P=np.concatenate([rng.uniform(-3,3,(B,ne)),rng.standard_normal((B,n))*10**rng.uniform(-1.5,.5,(B,n)),rng.uniform(-6,0,(B,1))],1)
    if n>3: P[:,:ne]=np.where(rng.random((B,ne))<.3,-8,P[:,:ne])
    h,wm=hv(P); sc=np.array([score(a,b) for a,b in zip(h,wm)]); k=np.argsort(-sc)[:60]; P,sc=P[k],sc[k]; sig=.3
    for it in range(150):
        i=rng.integers(0,60,300); j=rng.integers(0,60,(2,300)); C=P[i]+.6*(P[j[0]]-P[j[1]])*(rng.random((300,P.shape[1]))<.7)+rng.standard_normal((300,P.shape[1]))*sig*(rng.random((300,P.shape[1]))<.4)
        h,wm=hv(C); s2=np.array([score(a,b) for a,b in zip(h,wm)]); A=np.concatenate([P,C]); S=np.concatenate([sc,s2]); k=np.argsort(-S)[:60]; P,sc=A[k],S[k]; sig=max(sig*.97,1e-3)
    top.append((sc[0],P[0])); print('n',n,'restart',r,'best score',round(float(sc[0]),6),np.round(P[0],4).tolist(),flush=True)
best=float(max(t[0] for t in top)); print('n',n,'BEST',best)
# what the page says: no third window found for n=3, a third window found for n=4 and n=5
if not np.isfinite(best) or (best>0)!=(n>=4): print('FAILED: this differs from what the page says',file=sys.stderr); sys.exit(1)
print('three windows',('found' if n>=4 else 'not found'),'for n =',n)
