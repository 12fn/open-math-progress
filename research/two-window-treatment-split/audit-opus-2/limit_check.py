# Floating-point sanity check of Theorem A+ (AUDIT.md section 6) in its limit case r1=gamma=alpha1=beta2=0, any N, m, weights p2>=p1.
import numpy as np
rng=np.random.default_rng(7)
def e(D,mu,nu,r2,b1,a,l,T,p,K=1.):  # logistic pieces with n1 known; RK4 in ln n2
    N=D.shape[-1];n1=np.full(D.shape[:-1],mu);y=np.full(D.shape[:-1],np.log(nu))
    G=lambda y,n1:r2*(1-(n1+np.exp(y))/K)
    for i in range(N):
        d=D[...,i];m=80;h=1/m
        nf=lambda s:n1*np.exp(-b1*d*d*s*s)
        for j in range(m):
            s=j*h;F=lambda s,y:l*G(y,nf(s))-a*d
            k1=F(s,y);k2=F(s+h/2,y+h/2*k1);k3=F(s+h/2,y+h/2*k2);k4=F(s+h,y+h*k3);y=y+h/6*(k1+2*k2+2*k3+k4)
        n1=nf(1.);L=(1-l) if i<N-1 else T-(N-1)-l;M=K-n1;n2=np.exp(y)
        y=np.log(M/(1+(M/n2-1)*np.exp(-r2*M*L/K)))
    return p[0]*n1+p[1]*np.exp(y)
bad=0;inter=0;tot=0
for k in range(400):
    N=int(rng.integers(2,6));m=int(rng.integers(1,N));Dm=rng.uniform(.3,4);l=rng.uniform(.01,.9);te=N-1+l;T=te+np.exp(rng.uniform(-3,3))
    mu=rng.uniform(.05,.95);M0=1-mu;r2=5/(M0*(T-te));b1=np.exp(rng.uniform(-4,1));p=(rng.uniform(0,1),1.)
    if k%4==0:p=(1.,1.)
    nu=M0/(1+(M0/(M0/2)-1)*np.exp(r2*M0*te))
    if r2*te>60: continue  # keep RK4 non-stiff and nu representable
    D=rng.uniform(0,Dm,(4000,N))*(rng.random((4000,N))<.7)*np.exp(rng.uniform(-6,0,(4000,1)));s=D.sum(1);D*=np.minimum(1,m*Dm/np.maximum(s,1e-9))[:,None]
    v=e(D,mu,nu,r2,b1,0.,l,T,p);v0=e(np.zeros((1,N)),mu,nu,r2,b1,0.,l,T,p)[0]
    nz=b1*(D**2).sum(1)>1e-9
    tot+=1;w=(v[nz]-v0).min();bad+=w<=0
    if w<=0: print("fail",k,N,m,"r2 te",r2*te,"worst",w,"p",p)
print("limit a=0: trials",tot,"with a nonzero schedule at or below D=0:",bad)
