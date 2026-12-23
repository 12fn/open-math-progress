import mpmath as mp, numpy as np
from scipy.optimize import minimize_scalar
mp.mp.dps=25
c=mp.mpf('1.562239440914717547390505')
R=lambda t:2*c*(mp.exp(-c*t-t*t)*(c*c*t/2-c+c*t*t-t/2)-mp.exp(-2*c*t-t*t)*(c*c*t-c-(t+c)/2))
print("kappa_shoes",mp.quad(R,[0,1,3,8]))
cs=mp.mpf('1.51399407213240039508'); ks=cs**2/3*mp.quad(lambda t:t**4*mp.exp(-cs*t-t*t/2),[0,1,3,6,12]); print("kappa_socks",ks); assert abs(ks-mp.mpf("0.184909205667"))<1e-12
def Dsocks(n,c):
    from scipy.integrate import quad
    g=lambda t:c*c*t*np.exp(-c*t+n*np.log1p(t/n**.5)-t*n**.5)
    return c*c/(1+c*c)-quad(g,0,40,epsabs=1e-13,epsrel=1e-13,limit=400)[0]
for n in (9,100,10**4,10**6):
    r=minimize_scalar(lambda c:-Dsocks(n,c),bounds=(1,3),method='bounded',options=dict(xatol=1e-9)); print("socks",n,-r.fun,(0.18320006240871060+r.fun)*n**.5)
# exact shoes p(n,x): Q[M,M']=P(no match among M left, M' right of n equal colours)
def table(n,N):
    K=np.zeros((N+1,N+1)); K[0,0]=1
    j=np.arange(N+1)
    for M in range(N): K[M+1]=K[M]*j/n; K[M+1,1:]+=K[M,:-1]*(1-j[:-1]/n)
    Q=np.empty((N+1,N+1)); v=np.clip(1-j/n,0,1); w=np.ones(N+1)
    for m in range(N+1): Q[:,m]=K@w; w=w*v
    return Q
def Y0(Q,x):   # special colour completes first
    N=Q.shape[0]-1; q=1-x
    # a[k,M]=P(M nonspecial among k shoes), with >=1 special ; b = all nonspecial
    P=np.zeros(N+1); P[0]=1; tot=0
    # draw 2k+1 (left) completes: k left (none special), k right (>=1 special). draw 2k+2 (right): k+1 left (>=1 special), k right none special
    for k in range(N):
        A=P.copy(); A[k]-=q**k if k else 1.0
        tot+=x*q**k*(Q[k]@A)
        P2=P*x; P2[1:]+=P[:-1]*q
        B=P2.copy(); B[k+1]-=q**(k+1); tot+=x*q**k*(Q[:,k]@B); P=P2
    return tot
for n in (2,3,100,400,1600,6400):
    Q=table(n,int(7*n**.5)+8 if n>3 else 60)
    f=lambda x:-(x*x/(x*x+(1-x)**2/n)-Y0(Q,x))
    r=minimize_scalar(f,bounds=(1/n**.5/(1/n**.5+1) if n>3 else .4,min(.95,3/n**.5)),method='bounded',options=dict(xatol=1e-9)); print("shoes",n,-r.fun,(0.199808674053132294+r.fun)*n**.5,flush=True)
