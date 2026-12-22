"""Do cheap arguments already give the 2p bound?  Also: worst case of monotone profiles by local search."""
import sys; sys.dont_write_bytecode=True
import numpy as np
from recompute import cov_float
n=60
for p in (.55,.6,.75,.9,.99):
    M=cov_float(n,lambda k:p); K=(2*p*np.eye(n)-M)/(2*p-1)
    print(p,'Gershgorin bound on lambda_max',round(max(abs(M).sum(1)),3),'target',2*p,'| min K entry',K.min().round(12))
    # after quotienting by the source's constant 2x2 blocks (pair sums)
    Q=np.array([[M[2*i:2*i+2,2*j:2*j+2].sum()/2 for j in range(n//2)] for i in range(n//2)])
    print('   pair-sum block: Gershgorin',round(max(abs(Q).sum(1)),3),'true max',round(np.linalg.eigvalsh(Q)[-1],5))
# is the same bound true conditionally on a nonzero start (would allow a one-line conditioning/induction)?
def start(s0,p,n):
    N=n+abs(s0)+2; size=2*N+1; s=np.arange(size)-N
    up=np.where(s==0,.5,np.where(s<0,p,1-p)); dn=1-up
    def st(m,sg):
        o=np.zeros(size); o[1:]+=(m*up)[:-1]; o[:-1]+=sg*(m*dn)[1:]; return o
    law=np.zeros(size); law[N+s0]=1; M=np.eye(n); mu=np.zeros(n)
    for i in range(n):
        mu[i]=(law*(up-dn)).sum(); g=st(law,-1)
        for j in range(i+1,n): M[i,j]=M[j,i]=(g*(up-dn)).sum(); g=st(g,1)
        law=st(law,1)
    return M,M-np.outer(mu,mu)
for p in (.6,.75,.9):
    print(p,[(s0,)+tuple(round(np.linalg.eigvalsh(X)[-1]/(2*p),4) for X in start(s0,p,40)) for s0 in (0,1,2,5)],'(start, second moment/2p, covariance/2p)')
rng=np.random.default_rng(7)
def ex(x,n=12):
    f=lambda k:x[min(k,len(x))-1] if k>0 else .5
    return np.linalg.eigvalsh(cov_float(n,f))[-1]-2*x[-1]
top=-9
for r in range(40):
    x=np.sort(.5+rng.random(rng.integers(2,6))/2)
    if rng.random()<.5: x[-1]=1
    v=ex(x)
    for it in range(250):
        y=x.copy(); y[:-1]=np.clip(y[:-1]+rng.normal(0,.05,len(x)-1),.5,x[-1]); y.sort()
        u=ex(y)
        if u>v: x,v=y,u
    top=max(top,v)
print('open question: best excess lambda-2M_cap after local search',top)
# how far does (weighted) Gershgorin on the pair-sum block go?  spectral radius of |Q| is the best weighted bound
for p in (.51,.55,.6,.65,.68,.7,.72,.74,.76,.8,.85):
    m=200; M=cov_float(m,lambda k:p)
    Q=M.reshape(m//2,2,m//2,2).sum((1,3))/2
    print(p,'2p',2*p,'plain',round(abs(Q).sum(1).max(),4),'best weighted',round(np.linalg.eigvalsh(abs(Q))[-1],4),'true',round(np.linalg.eigvalsh(Q)[-1],4))
