"""Section 8 realization, numerically at high precision; random-start endpoint; bounds on random robust graphs."""
import random,sys
sys.dont_write_bytecode=True
import enum_own as O
from fractions import Fraction as Fr
from mpmath import mp,mpf,matrix,sqrt
mp.dps=40
def abg(n,E,rho):  # C+tE from (M at x=1,2,): G = C+tE exact under joint robustness
    def G(x):
        M=matrix(n)
        for a,b,l,k in E:
            r=k*mpf(x)**l; M[a,a]+=r
            if b<n:M[a,b]-=r
        return M**-1
    G1,G2=G(1),G(2);EE=(G1-G2)*2;C=G1-EE
    assert max(abs(v) for v in (G(5)-C-EE/5))<mpf(10)**-20*max(1,max(abs(v) for v in G1))
    one=matrix([1]*n);r=matrix([rho])
    f=lambda A:(r*A*one)[0]
    A,B=f(C),f(EE)
    return A,B,2*f(C*C)/A**2-1,2*f(EE*EE)/B**2-1,f(C*EE+EE*C)/(A*B)-1
def realize(v,w,gam,r):
    v,w,gam=map(mpf,(v,w,gam));eps=mpf(1)/r**2;a=1-eps
    if v*w>=1:
        p,q=1/(1+v),1/(1+w);at=[(p,1/p,0),(q,0,1/q)]
        if 1-p-q>mpf(10)**-30:at.append((1-p-q,0,0))
    else:
        p=(w/(1+w)+1/(1+v))/2;s=sqrt(p*(1-p))
        at=[(p,1+sqrt(v)*(1-p)/s,1-sqrt(w)*(1-p)/s),(1-p,1-sqrt(v)*p/s*1,1+sqrt(w)*p/s)]
    cov=sum(p*u*z for p,u,z in at)-1
    lv=sqrt((v-eps**2-a*a/r)/(v*(1+mpf(1)/r)));lw=sqrt((w-eps**2-a*a/r)/(w*(1+mpf(1)/r)))
    g0=lv*lw*cov;assert 0<lv<a and 0<lw<a and g0<gam,(lv,lw,g0)
    E=[];n=1;ends=[]
    for p,u,z in at:
        U=a+lv*(u-1);V=a+lw*(z-1);E.append((0,n,0,p/eps))
        for i in range(2*r):
            k=r/U if i<r else r/V;l=int(i>=r)
            if i<2*r-1:E.append((n,n+1,l,k))
            else:ends.append((n,l,k))
            n+=1
    L=n;X=n+1;n+=2
    for q,l,k in ends:E.append((q,L,l,k))
    eta=eps/(2*(gam-g0));E+=[(L,n,1,2/eps),(L,X,0,eta),(X,L,0,eta)]
    return n,E,abg(n,E,[1]+[0]*(n-1))
for v,w,gm,r in ((2,1,-.9,25),(4,mpf(1)/2,-.85,30),(mpf(1)/3,mpf(1)/4,-.24,30),(mpf(1)/2,1,5,8),(1,1,-.94,40)):
    n,E,R=realize(v,w,gm,r);print('realize v,w,gamma',float(v),float(w),gm,'n',n,'got',[mp.nstr(z,12) for z in R])
# endpoint: branch constant-only, branch label-one only, v=w=3
v=w=mpf(3);p=mpf(1)/2;b=p*(1+v)-1
print('endpoint scv needed',b,'; one exponential stage each')
print([mp.nstr(z,12) for z in abg(2,[(0,2,0,1/(1/p)),(1,2,1,p)],[p,1-p])])
# bounds on random joint-robust graphs, extreme rates
rng=random.Random(9);cnt=0;mn=10;mr=10;mal=0
for n in (2,3,4,5):
    for E in O.rgen(n,None,25000,rng):
        supp=(0,) if rng.random()<.5 else tuple(range(min(n,2)))
        if not O.ok(n,E,supp):continue
        c0,c1=O.closed(n,E,0),O.closed(n,E,1)
        if c0+c1!=n or not c0 or not c1:continue
        k=[mpf(10)**rng.uniform(-3,3) for _ in E];mp.dps=60
        rho=[1] +[0]*(n-1) if len(supp)==1 else [mpf(1)/3,mpf(2)/3]+[0]*(n-2)
        A,B,v,w,g=abg(n,[e+(q,) for e,q in zip(E,k)],rho)
        if A<mpf(10)**-20 or B<mpf(10)**-20:continue
        cnt+=1
        assert 1/v<=c1+1e-9 and 1/w<=c0+1e-9 and g>-sqrt(v*w) and g>=-1-1e-9,(E,k)
        if len(supp)==1: assert g>-1; mn=min(mn,g)
        else: mr=min(mr,g)
        assert mpf(1)/n-sqrt(max(0,(v-mpf(1)/n)*(w-mpf(1)/n)))<=g+1e-9
        mal=max(mal,g/(v*w)-max(1/v,1/w))
print('bounds ok on',cnt,'min gamma fixed',mp.nstr(mn,8),'random',mp.nstr(mr,8),'max alpha-max(N)',mp.nstr(mal,5))
