import numpy as np
from scipy.special import lambertw
from scipy.optimize import brentq
def low(r):            # y in (0,1): y e^-y = r e^-1  (r<=1)
    r=np.minimum(np.asarray(r,float),1.0); y=-lambertw(-r*np.exp(-1),0).real   # scipy gives nan at the branch point
    y=np.where(np.isnan(y)|(1-r<1e-12),1-np.sqrt(2*np.maximum(1-r,0)),y)
    return np.where(r>=1,1.0,y)
class Br:
    def __init__(s,w,i):
        s.q=np.delete(w,i)/w[i]; W=w.max()
        L=np.log(W/w[i]); s.a=0. if L==0 else brentq(lambda a:a-np.log1p(a)-L,1e-300,2*L+10*np.sqrt(L)+1,xtol=1e-15)
    def y(s,t): return low(s.q*(1+t)*np.exp(-t))
    def S(s,t): return 1+t+s.y(t).sum()
    def T(s,t): y=s.y(t); return (t*y/(1-y)).sum()/(1+t)
    def H(s,t): y=s.y(t); p=t*y/(1-y); return (p*(1-(t/(1-y))**2)).sum()
def last(f,a):         # unique downward root of T=1 right of a
    h=1.
    while f(a+h)>=1: h*=2
    e=h*.5
    while f(a+e)<=1:
        e*=.5
        if e<1e-9: raise ValueError('left')
    return brentq(lambda t:f(t)-1,a+e,a+h,xtol=1e-14)
def info(w):
    """thresholds: C, list of Dmin per index (None = monotone from C), U or None"""
    w=np.asarray(w,float); W=w.max(); k=int((w==W).sum()); q=len(w)
    b=low(w/W); b[w==W]=1; C=b.sum(); A=b[w<W]/(1-b[w<W]); R=A.sum()
    Dm=[];U=None
    for i in range(q):
        B=Br(w,i)
        if w[i]<W or k>=3 or (k==2 and R>4/3): 
            t=last(B.T,B.a); Dm.append(B.S(t))
        elif k==2: Dm.append(None)
        else:
            tp=brentq(B.H,1e-7,1.); 
            if B.T(tp)<=1: Dm.append(None)
            else:
                t1=brentq(lambda t:B.T(t)-1,1e-12,tp,xtol=1e-15); t2=last(B.T,tp); U=B.S(t1); Dm.append(B.S(t2))
    if k>=3 or (k==2 and R>4/3): U=C
    return dict(C=C,D=Dm,U=U,k=k,R=R)
def count(w,B):
    I=info(w); w=np.asarray(w); W=w.max(); n=0
    if I['k']==1 and I['U'] is not None:
        n+= (B<=I['C'])+(I['C']<B<I['U'])
    else: n+= (B<I['C']) or (B==I['C'] and (I['k']==1 or (I['k']==2 and I['R']<=4/3)))
    for d in I['D']: n+= (B>I['C']) if d is None else (B>d)
    return int(n),I
# ---------- spatial side: real points in R^{q-1}, sigma=1
def simplex(q,B,rng):
    E=np.eye(q)-1/q; u,s,vt=np.linalg.svd(E); X=E@vt[:q-1].T   # q points, mutual distance sqrt2
    Q,_=np.linalg.qr(rng.normal(size=(q-1,q-1))); return np.sqrt(B)*X@Q+rng.normal(size=q-1)
def fgh(u,mu,lw):
    d=u[:,None,:]-mu[None]; e=lw-.5*(d**2).sum(-1); m=e.max(1,keepdims=True); r=np.exp(e-m); s=r.sum(1,keepdims=True); r/=s
    f=m[:,0]+np.log(s[:,0]); g=-(r[:,:,None]*d).sum(1)
    H=np.einsum('ni,nia,nib->nab',r,d,d)-g[:,:,None]*g[:,None,:]; H-=np.eye(u.shape[1]); return f,g,H
def ascend(u,mu,lw,it=300):
    u=u.copy(); act=np.ones(len(u),bool)
    for _ in range(it):
        ix=np.where(act)[0]
        if len(ix)==0: break
        f,g,H=fgh(u[ix],mu,lw); l,V=np.linalg.eigh(H)
        c=np.einsum('nab,na->nb',V,g); st=np.einsum('nab,nb->na',V,c/np.maximum(np.abs(l),1e-9))
        nrm=np.linalg.norm(st,axis=1); st*=np.minimum(1,.3/np.maximum(nrm,1e-300))[:,None]
        a=np.ones(len(ix)); done=np.zeros(len(ix),bool)
        for _ in range(30):
            f2=fgh(u[ix]+a[:,None]*st,mu,lw)[0]; bad=f2<f-1e-15*(1+abs(f)); 
            if not bad.any(): break
            a[bad]*=.5
        a[bad]=0
        u[ix]+=a[:,None]*st
        act[ix[(np.linalg.norm(g,axis=1)<1e-13)|(a==0)|(a*nrm<1e-14)]]=False
    return u
def modes(w,B,rng,n=200,extra=None,tol=1e-6):
    q=len(w); mu=simplex(q,B,rng); lw=np.log(w)
    P=[np.eye(q),np.full((1,q),1/q),rng.dirichlet(np.ones(q),n//3),rng.dirichlet(np.full(q,.2),n//3),rng.dirichlet(np.full(q,8.),n//3)]
    P.append((np.asarray(w)/sum(w))[None]); 
    b=low(np.asarray(w)/max(w)); P.append((b/b.sum())[None])
    if extra is not None: P.append(extra)
    u=ascend(np.vstack(P)@mu,mu,lw); f,g,H=fgh(u,mu,lw); l=np.linalg.eigvalsh(H)[:,-1]
    G=np.linalg.norm(g,axis=1); good=(G<1e-9)&(l<-1e-8); und=(~good)&(l<1e-6)
    reps=[]
    for x in u[good]:
        if all(np.linalg.norm(x-y)>tol for y in reps): reps.append(x)
    return len(reps),int(und.sum()),reps,mu,(max([-1e9]+list(l[good])))
