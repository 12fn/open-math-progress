"""Ties: when all s-d paths keep the same share of ants, the steady states form a continuum. This linearises the full map (scent, forward and
backward flows on every edge, with the delay) at random steady states of random acyclic tie networks. Apart from the eigenvalue 1 that belongs to
the continuum, no eigenvalue may lie outside the unit disc. Evidence for a conjecture, not a proof.
usage: tie_spectrum.py seed STATES"""
if not __debug__: raise SystemExit("refuses to run under -O")
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1])); want=int(sys.argv[2])
worst=[];cnt=0
def inst():
    n=int(rng.integers(3,8)); L=rng.uniform(.2,.95)
    A=np.triu(rng.random((n,n))<L,1)
    for v in range(1,n-1):
        if not A[:v,v].any(): A[rng.integers(0,v),v]=True
        if not A[v,v+1:].any(): A[v,rng.integers(v+1,n)]=True
    if not A[0].any(): A[0,n-1]=True
    W=np.where(A,10**rng.uniform(-3,3,(n,n)),0); P=W/np.maximum(W.sum(1,keepdims=True),1e-300)
    h=np.zeros(n);h[0]=1; Pi=np.zeros((n,n))
    for v in range(n-1): Pi[v]=h[v]*P[v]; h+=Pi[v]
    lev=np.exp(-np.sort(rng.random(n))*rng.choice([0,.1,1,5,15]))
    sub=rng.random()
    E=[];pi=[];a=list(lev);m=[1.]*n; b=list(lev)   # lev at vertex
    for u in range(n):
        for v in range(n):
            if A[u,v]:
                extra=int(rng.integers(0,3)) if sub<.5 else 0
                if lev[u]!=lev[v] or extra or sub<.2:
                    prev=u
                    for j in range(max(1,extra)):
                        x=len(m); mm=lev[v]/lev[u] if j==0 else 1.; m.append(mm); E.append((prev,x)); pi.append(Pi[u,v]); prev=x
                    E.append((prev,v)); pi.append(Pi[u,v])
                else: E.append((u,v)); pi.append(Pi[u,v])
    return n,E,np.array(pi),np.array(m),lev
def build(n,E,pi,mv,f,b,d):
    m=len(E); U=np.array([e[0] for e in E]);V=np.array([e[1] for e in E]); N=len(mv); D=n-1
    # flows: solve linear by depth using path-independence: forward level a (after v)
    lf=np.full(N,np.nan); lf[0]=1
    ch=True
    while np.isnan(lf).any():
        for u,v in E:
            if not np.isnan(lf[u]) and np.isnan(lf[v]): lf[v]=lf[u]*mv[v]
    lb=np.full(N,np.nan); lb[D]=1
    while np.isnan(lb).any():
        for u,v in E:
            if not np.isnan(lb[v]) and np.isnan(lb[u]): lb[u]=lb[v]*mv[u]
    F=f*lf[U]*pi; B=b*lb[V]*pi; ku=(1-d)/d; p=(F+B)/ku
    I=np.eye(m); dp=np.hstack([d*I]*3)
    So=(U[:,None]==U[None]).astype(float); Si=(V[:,None]==V[None]).astype(float)
    out=So@p; inn=Si@p; Fu=So@F; Bv=Si@B
    AF=(U[:,None]==V[None])*mv[U][:,None]; AB=(V[:,None]==U[None])*mv[V][:,None]
    assert np.allclose(np.where(U==0,f*pi[U==0].sum(),AF@F),Fu) and np.allclose(Fu*p/out,F) and np.allclose(Bv*p/inn,B)
    Z=np.zeros((m,m))
    dF=np.diag(p/out)@np.hstack([Z,AF,Z])+np.diag(Fu/out)@dp-np.diag(Fu*p/out**2)@So@dp
    dB=np.diag(p/inn)@np.hstack([Z,Z,AB])+np.diag(Bv/inn)@dp-np.diag(Bv*p/inn**2)@Si@dp
    s=np.concatenate([p,F,B]); J=np.vstack([dp,dF,dB]); return J/s[:,None]*s[None], m-N+1
if __name__=='__main__':
  while cnt<want:
    n,E,pi,mv,lev=inst()
    if len(E)>45: continue
    f,b=10**rng.uniform(-3,3,2); d=rng.choice([rng.uniform(.01,.99),1e-3,.999])
    if pi.min()<1e-12: continue
    J,k=build(n,E,pi,mv,f,b,d)
    if k<1: continue
    ev=np.linalg.eigvals(J); cnt+=1
    idx=np.argsort(abs(ev-1)); rest=ev[idx[k:]]; w=rest[np.argmax(abs(rest))]; neut=abs(ev[idx[:k]]-1).max()
    worst.append((abs(w),w,neut,n,len(E),k,d,f/b,lev[-1])); worst.sort(key=lambda t:-t[0]); worst=worst[:6]
    assert neut<1e-5,("the continuum is not neutral",neut); assert abs(w)<1+1e-6,("eigenvalue outside",abs(w),w)
  print("tie states",cnt,"largest modulus apart from the continuum: 1 %+.1e"%(worst[0][0]-1)); print("ALL OK")
