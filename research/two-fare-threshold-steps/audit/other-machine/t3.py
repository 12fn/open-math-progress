# three fares, own solver: widths, and the explicit super/subsolutions of several-fares.md against the exact programme
import sys,time; sys.path.insert(0,sys.argv[1])
from dp import *
from mpmath import mp,mpf,log,exp,sqrt,pi,loggamma,ceil
mp.dps=50
def pk(k,mu):
    if k<0: return mpf(0)
    if mu<=0: return mpf(k==0)
    return exp(-mu+k*log(mu)-loggamma(k+1))
t0=time.time()
for lam,p,N,P in (((1,1,1),(4,2,1),200,300),((1,1,1),(10,9,1),200,300),((1,1,1),(1000,2,1),200,300),((Fr(1,2),1,Fr(3,10),2),(10,5,4,1),200,300)):
    s=DP(lam,p,N,P).run()
    for j in range(1,s.k):
        Lj=sum(map(float,lam[:j+1]));Li=sum(map(float,lam[:j]));de=math.log(Lj/Li)/float(lam[j]);T=[s.f(v) for v in s.T[j]]
        print(lam,p,'fare',j+1,'delta %.6f'%de,['n=%d width-delta %.2e off %.4f'%(n,T[n]-T[n-1]-de,T[n]-n*de) for n in(50,100,200)],flush=True)
lam=(1,6,30);p=(3,2,1);N=45;P=500
hist=[];s=DP(lam,p,N,P)
def hook(s,b): hist.append((s.t,s.D))
s.run(hook=hook)
M=lambda v: mpf(v)/mpf(2)**P
T=[[M(v) for v in r] for r in s.T]; T.append([mpf(0)]*(N+1)); 
L=[0,1,7,37]; A=[None,None]+[mpf(lam[j-1])/log(mpf(L[j])/L[j-1]) for j in(2,3)]
sm=lambda f,lo: None
def acc(f,start,peak):
    tot=mpf(0);i=start
    while True:
        v=f(i);tot+=v;i+=1
        if i>peak+3 and abs(v)<=mpf(10)**-25*abs(tot): return tot
for j in (3,2):
    a=A[j];x=L[j-1]/a;y=L[j]/a;rho=x*exp(1-x);lj=lam[j-1]
    gp=mpf(1);gm=mpf(1);d=mpf(p[0]-p[j-1])
    kap=mpf(L[j])/A[j+1] if j<3 else mpf(0)
    kp=max(A[j-1]/L[j-1],mpf(1)/2) if j>2 else mpf(1)/2
    sig=min(acc(lambda i:(nu-z)/(z+i)*pk(nu+i,y*(z+i)),1,(nu-y*z)/(y-1)) for nu in (1,2,3,4,6,10,20,50,150) for z in ([kap*nu/y*r/6 for r in range(7)] if kap else [mpf(0)]))
    sigp=min(acc(lambda k:(mu-n)/(mu+k)*pk(n+k,x*(mu+k)),0,(x*mu-n)/(1-x)) for mu in (mpf(1),mpf(2),mpf(5),mpf(12),mpf(40),mpf(150)) for n in sorted({0,int(kp*x*mu),int(kp*x*mu)//2}))
    # l' for the neighbours: measured from the exact programme (enough for n<=N)
    lp_up=0 if j==3 else max(1,int(ceil(max(T[j][n]*A[j+1]-n for n in range(1,N+1)))))
    lp_lo=0 if j==2 else max(1,int(ceil(max(n-T[j-2][n]*A[j-1] for n in range(1,N+1)))))
    lu=max(1,lp_up,int(ceil(((gp/gm)*mpf(L[j])/L[j-1]*rho/(sig*(1-rho)))**2/(2*pi))))
    ll=max(1,int(ceil(2*lp_lo/x)),int(ceil(((d/gp)*y/(sigp*(1-rho)))**2/(2*pi))))
    print('fare',j,'kap %.3f sigma %.4f kap\' %.3f sigma\' %.4f l_up %d l_low %d'%(kap,sig,kp,sigp,lu,ll),flush=True)
    C1=gp*exp((y-1)*lu)/sig;C2=gm*sqrt(2*pi*lu)*x**lu
    B1=d*exp((1-x)*ll)/sigp;B2=gp*sqrt(2*pi*ll)*exp(-(y-1)*ll)/y
    Gp=lambda n,t:exp(n*log(y)-(y-1)*a*t); Gm=lambda n,t:exp(n*log(x)+(1-x)*a*t)
    Dk=lambda n,k,mu:(n+k-mu)/mu*pk(n+k,mu) if mu>0 else pk(n+k-1,mpf(0))-pk(n+k,mpf(0))
    def ub(n,t):
        if a*t<=n+lu: return Gp(n,t)*C1*rho**lu*acc(lambda i:rho**i*Dk(n,lu+i,a*t+i),1,(n+lu-y*a*t)/(y-1))
        return Gm(n,t)*C2*Dk(n,lu,a*t)
    def lb(n,t):
        if a*t<=n-ll: return Gp(n,t)*B2*Dk(n,0,a*t+ll)
        return Gm(n,t)*B1*acc(lambda k:rho**k*Dk(n,k,a*t+k+ll),0,(x*(a*t+ll)-n)/(1-x))
    up=lambda j,n: T[j-1][n] if j>1 else mpf('inf')
    wA=min(ub(n,T[j][n]) if j<3 else ub(n,mpf(0)) for n in (1,2,5,20,45))/gp
    wB=min(ub(n,mpf(n+lu+z)/a) for n in (0,1,5,45,300) for z in (mpf(1)/2,3,20,60,200,(n+lu)*(1/x-1)))/gm
    wAp=max(lb(n,mpf(z)/a) for n in (ll+1,ll+2,ll+20,3*ll) for z in (0,mpf(1)/2,3,ll//10))/gp
    wBp=max(lb(n,T[j-2][n]) for n in (1,2,5,20,45))/d if j>2 else None
    w0=max(lb(0,mpf(z)) for z in (0,1,5))/d
    # differential inequality in the cells
    cu=max(-(C1*rho**lu*acc(lambda i:rho**i*Dk(n-1,lu+i,n-1+lu+b+i),1,5))/(exp(lj*((n-1+lu+b)/a-n/a))*(-C2*Dk(n-1,lu,n-1+lu+b))) for n in (1,2,10,60) for b in (mpf(1)/100,mpf(1)/2,mpf(99)/100))
    cl=max(exp(lj*((n-1-ll+b)/a-n/a))*B1*acc(lambda k:-rho**k*Dk(n-1,k,n-1+b+k),0,5)/(-B2*Dk(n-1,0,n-1+b)) for n in (ll+1,ll+2,ll+40) for b in (mpf(1)/100,mpf(1)/2,mpf(99)/100))
    print('  (A) min ub/g+ at T^{j+1}: %.4f >=1 ; (B) min ub/g-: %.4f >=-1 ; (A\') max lb/g+ %.4f <=1 ; (B\') max lb/d: %s, n=0: %.6f <=-1 ; cells %.4f %.4f <=1'%(wA,wB,wAp,'-' if wBp is None else '%.4f'%wBp,w0,cu,cl),flush=True)
    bad=0;cnt=0
    for tt,DD in hist[::9]:
        t=M(tt)
        for n in (1,2,4,8,15,25,35,45):
            if t<T[j][n]: continue
            u=p[j-1]-M(DD[n]);cnt+=1
            if not (lb(n,t)<=u<=ub(n,t)): bad+=1
    print('  sandwich points',cnt,'violations',bad,flush=True)
    assert all(-l<=T[j-1][n]*a-n<=lu for l in[ll] for n in range(1,N+1))
print('%.0fs'%(time.time()-t0))
