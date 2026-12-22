"""Named designs: stationary law solved independently (linear algebra on the two-step chain),
lambda_max of the stationary and parity-started covariances, versus formula (2), and versus balance start."""
from core import *
import math
def stat(b,S):
    s=np.arange(-S,S+1); bs=np.sign(s)*np.asarray(b)[np.abs(s)]
    P=np.zeros((2*S+1,)*2)
    for i in range(2*S+1):
        if i<2*S: P[i,i+1]=(1-bs[i])/2
        if i>0: P[i,i-1]=(1+bs[i])/2
        P[i]/=P[i].sum()
    A=np.vstack([P.T-np.eye(2*S+1),np.ones(2*S+1)]); r=np.zeros(2*S+2); r[-1]=1
    pi=np.linalg.lstsq(A,r,rcond=None)[0]; return pi/pi.sum()
def run(name,b,ns=(50,200,800)):
    S=len(b)-1; R=R_of(b); pi=stat(b,S); par=(np.arange(-S,S+1)%2==0)
    out=[]
    for n in ns:
        o=[]
        for init in (pi,np.where(par,pi,0)*2,np.where(~par,pi,0)*2):
            o.append(lam(cov(b,n,init)))
        nb=b if b[-1]==1 else b+[b[-1]]*0
        o.append(lam(cov(b,n,np.eye(2*S+1)[S]))); out.append(o)
    print(name,'1+R=%.8f'%(1+R)); [print('   n=%d stat %.6f even %.6f odd %.6f | balance %.6f'%(n,*o)) for n,o in zip(ns,out)]
    return R
for B in (1,2,3,5): run('bigstick %d'%B,[0.]+[0.]*(B-1)+[1.])
for B,p in ((2,.75),(3,2/3),(4,.6),(5,.9)):
    m=2*p-1;h=(1-p)/p
    R=run('chen B=%d p=%.3f'%(B,p),[0.]+[m]*(B-1)+[1.])
    rk=[m+(1-m)*(-h)**(B-k) for k in range(1,B+1)]
    assert abs(R-sum(h**(k-1)*rk[k-1]**2 for k in range(1,B+1))/sum(h**(k-1) for k in range(1,B+1)))<1e-14
for a in (.25,1,2,5):
    S=60 if a<1 else 30 if a==1 else 12
    b=[0.]+[(k**a-1)/(k**a+1) for k in range(1,S+1)]
    R=run('ABCD a=%g'%a,b)
    # truncation bound of section 4
    for L in (3,5,8):
        c=[math.factorial(k)**-float(a) for k in range(L+1)]
        rr=[sum((-1)**(j-k)*(c[j-1]-c[j]) for j in range(k,L+1))/c[k-1] for k in range(1,L+1)]
        RL=sum(c[k-1]*rr[k-1]**2 for k in range(1,L+1))/sum(c[:L]); bd=(2*L*c[L]+2*c[L]/(1-(L+1)**-float(a)))/sum(c[:L])
        assert abs(RL-R)<=bd,(a,L,RL,R,bd)
rng=np.random.default_rng(3)
mx=0
for _ in range(20000):
    b=[0.]+list(np.sort(rng.random(12)**rng.choice([.3,1,4])*rng.random())); b+= [b[-1]]*200
    M=max(b)
    if M<.02: continue
    b+=[b[-1]]*int(20/M); mx=max(mx,R_of(b)/M**2)
print('max R/M^2 over random monotone',mx)
