# Checks Lemma 9.5a (proof.md): renewal formula and strict monotonicity of p, x0, eta along rays and in k, gamma = 0, no restriction on the rates. Asserts; refuses -O.
# (1) exact: both sides as Taylor series in a with rational coefficients. (2) partial sums of the series against the bound used for convergence. (3) signs of the parameter
# derivatives, from the site system alone (Taylor series of the system and of its derivative, 60 to 260 digits). (4) f1 on rays and in k from its definition, by quadrature.
import sys,random
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as Fr
import mpmath as mp
import numpy as np
from scipy.linalg import expm
seed=int(sys.argv[1]) if len(sys.argv)>1 else 1;num=int(sys.argv[2]) if len(sys.argv)>2 else 400;random.seed(seed);J=30
# series are lists c with f(a) = sum c_j a^j/j!; then (f*g)_{i+j+1} = sum c_i d_j
def conv(c,d):
    o=[0*c[0]]*len(c)
    for i in range(len(c)):
        if c[i]!=0:
            for j in range(len(c)-1-i): o[i+j+1]+=c[i]*d[j]
    return o
ex=lambda q,n=J:[(-q)**j for j in range(n)]
def site(r,s,b,Q,k,n=J):                                  # x0,x1,x2,eta from the site equations of section 0
    R=r-Q;y=[1,0*r,0*r,0*r];o=[]
    for _ in range(n): o.append(y);x0,x1,x2,e=y;y=[-r*x0+s*(x1+x2),R*x0-(s+k)*x1,Q*x0+k*x1-(s+b)*x2,x0-(s+k)*e]
    return [list(c) for c in zip(*o)]
def wfun(r,s,b,Q,k,n=J):                                  # Taylor coefficients of w = e^{-sa}W(a) from the statement: B = e^{-k.}+k e^{-k.}*e^{-b.}, W = (R/r)B+(Q/r)e^{-b.}
    B=[x+k*y for x,y in zip(ex(k,n),conv(ex(k,n),ex(b,n)))];W=[(r-Q)/r*x+Q/r*y for x,y in zip(B,ex(b,n))]
    binom=lambda j,i:mp.binomial(j,i) if isinstance(r,mp.mpf) else __import__('math').comb(j,i)
    return [sum(binom(j,i)*(-s)**(j-i)*W[i] for i in range(j+1)) for j in range(n)]
rq=lambda:Fr(random.randint(1,400),random.randint(1,60))
for _ in range(12):
    r,b,k=rq(),rq(),rq();s=1+rq();Q=r*Fr(random.randint(1,99),100);x0,x1,x2,eta=site(r,s,b,Q,k);w=wfun(r,s,b,Q,k)
    rhs=[u+r*s*v for u,v in zip(ex(r),conv(ex(r),conv(w,x0)))];assert rhs==x0,'x0 renewal'
    assert [u+r*v for u,v in zip(x0,conv(w,x0))]==[u+v+t for u,v,t in zip(x0,x1,x2)],'p formula'
    assert conv(ex(s+k),x0)==eta and [(r-Q)*e for e in eta]==x1,'eta'
    kap=[r*s*v for v in conv(ex(r),w)];term=ex(r);tot=list(term)    # x0 = sum_j kap^{*j}*e^{-r.}; term j starts at order 2j, so J/2 terms give all J coefficients
    for j in range(1,J//2+1): term=conv(kap,term);assert all(c==0 for c in term[:2*j]);tot=[u+v for u,v in zip(tot,term)]
    assert tot==x0,'series'
print('(1) renewal formulas exact to order %d at 12 rational points'%J)
mp.mp.dps=60;ev=lambda c,t:mp.fsum(u*t**j/mp.factorial(j) for j,u in enumerate(c));mxr=0
for _ in range(6):
    r,b,k=(mp.mpf(random.uniform(.1,3)) for _ in range(3));s=mp.mpf(random.uniform(1,3));Q=r*mp.mpf(random.random());T=mp.mpf(1);n=70
    x0=site(r,s,b,Q,k,n)[0];w=wfun(r,s,b,Q,k,n);kap=[r*s*v for v in conv(ex(r,n),w)];term=ex(r,n);S=ev(term,T)
    for j in range(1,13):
        term=conv(kap,term);tj=ev(term,T);bd=(r*s*T)**j*T**j/mp.factorial(j);assert 0<tj<=bd,('term bound',j);S+=tj;mxr=max(mxr,tj/bd);rest=mp.fsum((r*s*T)**i*T**i/mp.factorial(i) for i in range(j+1,90));assert 0<ev(x0,T)-S<=rest,('remainder',j)
print('(2) terms and remainders within the bound (r s T)^j T^j/j!, largest ratio',mp.nstr(mxr,4))
lu=lambda a,b:10**random.uniform(a,b);cnt=dict(sets=0,evals=0,off=0);neg=0;mind={}
for t in range(num):
    r,b,k=lu(-3,3),lu(-3,3),lu(-3,3);s=1+lu(-3,3);Y=lu(-3,3)
    if t%4==0: r=s*lu(0,2);k=r*lu(.0,1);b=k*lu(-1,1)       # the range not covered by section 12
    r,s,b,k,Y=map(mp.mpf,(r,s,b,k,Y));Q=r*Y/(1+Y);R=r-Q;sc=r+s+b+k;cnt['sets']+=1;far=t%8==0
    zmax=200 if far else 30;mp.mp.dps=260 if far else 80;n=1100 if far else 230
    for al in(1,0):
        dQ=al*Q*R/r;x=[mp.mpf(1),0,0,0];d=[mp.mpf(0)]*4;zs=[mp.mpf(z) for z in((1e-4,.01,.3,3,30,60,200) if far else(1e-6,1e-3,.05,.5,2,8,30))];X=[[mp.mpf(0)]*4 for _ in zs];Dd=[[mp.mpf(0)]*4 for _ in zs];pw=[mp.mpf(1) for _ in zs]
        for j in range(n):                                   # y' = V y, ydot' = V ydot + Vdot y, time in units 1/sc
            for i,z in enumerate(zs):
                for q in range(4): X[i][q]+=x[q]*pw[i];Dd[i][q]+=d[q]*pw[i]
                pw[i]*=z/(j+1)
            V=lambda y:[-r*y[0]+s*(y[1]+y[2]),R*y[0]-(s+k)*y[1],Q*y[0]+k*y[1]-(s+b)*y[2],y[0]-(s+k)*y[3]]
            vd=V(d);d,x=[(vd[0])/sc,(vd[1]-dQ*x[0]-k*x[1])/sc,(vd[2]+dQ*x[0]+k*x[1])/sc,(vd[3]-k*x[3])/sc],[y/sc for y in V(x)]
        for i,z in enumerate(zs):
            p=sum(X[i][:3]);pd=sum(Dd[i][:3]);assert p>0 and X[i][0]>0 and X[i][3]>0,'precision';cnt['evals']+=1
            for nm,u,ud in(('p',p,pd),('x0',X[i][0],Dd[i][0]),('eta',X[i][3],Dd[i][3])):
                assert ud<0,(nm,al,[mp.nstr(q,6) for q in(r,s,b,k,Y,z)]);assert -ud/u>mp.mpf(10)**(-60),'sign not resolved'
            if Dd[i][0]/p-X[i][0]*pd/p**2<0 or Dd[i][2]/p-X[i][2]*pd/p**2<0: neg+=1
print('(3) derivatives of p, x0, eta along rays and in k all < 0:',cnt['sets'],'sets,',cnt['evals'],'evaluations; u0dot or vdot negative in',neg)
x8,w8=np.polynomial.legendre.leggauss(12)
def f1(r,s,b,Y,k,m):                                      # (F-<x0 p^m>)/F+ by composite Gauss quadrature
    Q=r*Y/(1+Y);V=np.array([[-r,s,s],[r-Q,-(s+k),0],[Q,k,-(s+b)]]);sc=r+s+b+k;ed=np.r_[0,np.geomspace(1e-3/sc,42,60)];h=np.diff(ed);a=(ed[:-1,None]+h[:,None]*(x8+1)/2).ravel();W=(h[:,None]*w8/2).ravel()
    x=expm(a[:,None,None]*V)[:,:,0];F=(s+1)/(s+1+r);return (F-(W*np.exp(-a)*x[:,0]*x.sum(1)**m).sum())/(F*Y/(1+Y))
c4=0;res=0;br={}
while c4<max(30,num//4):
    r,b,k=lu(-1,2.5),lu(-2,2.5),lu(-1.5,3);s=1+lu(-2,2);Y=lu(-1.5,2);m=random.choice([1,1.5,2,4,20])
    if c4%4==0: s=1+lu(-2,1);r=s*lu(.1,1.5);k=r*lu(-.3,1);Y=lu(-1.5,-.2)   # Q < k, r > s
    if c4%4==1: r=s*lu(-2,0)
    v=[f1(r,s,b,Y*u,k*u,m) for u in(1,1.15,1.4,2)];q=[f1(r,s,b,Y,k*u,m) for u in(1,1.15,1.4,2)];c4+=1
    if min(abs(np.diff(v)))<1e-9 or min(abs(np.diff(q)))<1e-9: res+=1;continue
    assert (np.diff(v)<0).all() and (np.diff(q)>0).all(),(r,s,b,Y,k,m,v,q)
    key=('Q<k' if r*Y/(1+Y)<k else 'Q>=k',('r>s' if r>s else 'r<=s'));br[key]=br.get(key,0)+1
print('(4) f1 falls on rays and rises in k:',br,'; differences below 1e-9, not counted:',res);assert len(br)==4 and min(br.values())>=5 and res<=.25*c4
print('ALL PASS')
