# two fares: Q+-, intercept formula, sandwich and cell inequality of Section 2, wave of 6.1
import sys,time; sys.path.insert(0,sys.argv[1])
from dp import *
from mpmath import mp,mpf,log,exp,sqrt,pi,factorial,rf,loggamma
mp.dps=60
def pk(k,mu):
    if k<0: return mpf(0)
    if mu==0: return mpf(k==0)
    return exp(-mu+k*log(mu)-loggamma(k+1))
def sol(lam,p,Nmax,P,ns,sand=False):
    s=DP(lam,p,Nmax,P); M=lambda x: mpf(x)/mpf(2)**P
    l1,l2=[mpf(Fr(z).numerator)/Fr(z).denominator for z in lam]; L=l1+l2; p1,p2=[mpf(Fr(z).numerator)/Fr(z).denominator for z in p]
    a=l2/log(L/l1);x=l1/a;y=L/a;rho=x*exp(1-x);d=p1-p2;q=p2
    out=[]
    while s.th[1]<max(ns):
        b=s.step()
        if b and s.th[1] in ns:
            m=s.th[1];t=M(s.t);u=[p2-M(v) for v in s.D]
            gp=lambda n:y**n*exp(-(y-1)*a*t); gm=lambda n:x**n*exp((1-x)*a*t)
            terms=[(n-a*t)*u[n]/gp(n) for n in range(m+1,Nmax+1)]
            Qp=sum(terms);Qm=sum((a*t-n)*(-u[n])/gm(n) for n in range(m+1))
            X=log(l2*L*Qp/(2*a*(L-a)*Qm))/l2
            out.append((m,t-m/a,Qp,Qm,X))
            print(lam,p,m,'T-dn %.6f Q+ %.6f Q- %.6f formula %.6f lastterm %.1e'%(t-m/a,Qp,Qm,X,abs(terms[-1]/Qp)),flush=True)
    # extrapolate formula in n^-1/2 (quadratic) and T in 1/n
    (n1,A,_,_,X1),(n2,B,_,_,X2),(n3,C,_,_,X3)=out[-3:]
    import mpmath
    V=mpmath.matrix([[1,mpf(n)**-.5,mpf(1)/n] for n in(n1,n2,n3)]);r=mpmath.lu_solve(V,mpmath.matrix([X1,X2,X3]))
    V=mpmath.matrix([[1,mpf(1)/n,mpf(1)/n**1.5] for n in(n1,n2,n3)]);r2=mpmath.lu_solve(V,mpmath.matrix([A,B,C]))
    print('   extrapolated: formula %.5f   T_n-delta n %.5f'%(r[0],r2[0]),flush=True)
t0=time.time()
sol((1,1),(2,1),700,350,(100,200,400))
sol((1,1),(10,1),700,350,(100,200,400))
sol((1,3),(2,1),500,500,(75,150,300))
sol((1,1),(1001,1),700,350,(100,200,400))
sol((1,1),(Fr(101,100),1),700,350,(100,200,400))
print(time.time()-t0)
