"""Referee code. (1) exact test of the section 4 signature formulas on polynomials with prescribed multiplicities.
(2) finite motion of the (6,1) star at H_* with centres held fixed (g=0 centre bar), and none seen for (4,1)."""
import random, itertools
from fractions import Fraction as F
import sympy as sp
x=sp.Symbol('x')
def sig(M):
    M=[r[:] for r in M]; s=0
    while M:
        n=len(M); k=next((i for i in range(n) if M[i][i]!=0),None)
        if k is None:
            q=next(((i,j) for i in range(n) for j in range(n) if M[i][j]!=0),None)
            if q is None: return s
            i,j=q
            for c in range(n): M[i][c]+=M[j][c]
            for c in range(n): M[c][i]+=M[c][j]
            k=i
        p=M[k][k]; s+=1 if p>0 else -1
        M=[[M[i][j]-M[i][k]*M[k][j]/p for j in range(n) if j!=k] for i in range(n) if i!=k]
    return s
def T(S,h):
    S=sp.Poly(S,x); m=S.degree()
    if m<=0: return 0
    X=sp.zeros(m); c=S.monic().all_coeffs()[::-1]
    for i in range(m-1): X[i+1,i]=1
    for i in range(m): X[i,m-1]=-c[i]
    hX=sp.zeros(m)
    for q in sp.Poly(h,x).all_coeffs(): hX=hX*X+q*sp.eye(m)
    P=[]; Y=hX
    for _ in range(2*m-1): P.append(F(int(sp.numer(Y.trace())),int(sp.denom(Y.trace())))); Y=Y*X
    return sig([[P[i+j] for j in range(m)] for i in range(m)])
C=lambda S,h:sp.Rational(T(S,h)+T(S,sp.expand(x*h)),2)
random.seed(1); bad=n=0
for mults in [(),(2,),(4,),(1,1),(1,1,1,1),(2,2),(1,3),(3,1),(1,2,1),(2,1,1),(1,1,2)]:
    for _ in range(4):
        r=sorted(random.sample(range(1,30),len(mults))); R=sp.Integer(3)
        for a,m in zip(r,mults): R*=(x-sp.Rational(a,7))**m
        deg=sum(mults); 
        for _ in range((6-deg)//2): R*=((x+random.randint(1,5))*(x+random.randint(1,5)) if random.random()<.5 else (x+random.randint(-3,3))**2+random.randint(1,4))
        R=sp.expand(R); N=[];Z=[];S=R
        for j in range(1,5):
            h=sp.diff(R,x,j); N.append(C(S,sp.expand(h*h)));Z.append(C(S,h)); S=sp.gcd(S,h)
        w=(N[0]+N[2])/2;i=(N[1]+Z[1]+N[3]+Z[3])/2
        neg=False;tw=ti=0
        for m in mults:
            if m%2: neg=not neg; tw+=neg
            elif not neg: ti+=1
        n+=1; bad+=(w,i)!=(tw,ti); bad+=(C(R,sp.Integer(1))>0)!=(len(mults)>0)
print('gap formulas on',n,'prescribed cases, wrong:',bad)
from flex_full import *
mp.dps=60
s,c,a,b,H=data(6,1); X,Y,xx,M=wave(6,1,H); P0=coords(6,1,H,[mpf(0)]*6,[mpf(0)]*6,mpf(0),mpf(0))
for t in (mpf('.01'),mpf('.001')):
    def cl(mu): return closure(6,1,H,[p+t*mu for p in X],[p-t*mu for p in Y],t,mpf(0))
    v0=cl(mpf(0)); lo=mpf(0);hi=None
    for k in range(1,400):
        for sg in (1,-1):
            if cl(sg*mpf(k)/20)*v0<0: hi=sg*mpf(k)/20;break
        if hi is not None: break
    mu=findroot(cl,(hi*mpf(k-1)/k,hi),solver='anderson',tol=1e-110,maxsteps=300)
    P=coords(6,1,H,[p+t*mu for p in X],[p-t*mu for p in Y],t,mpf(0)); e,m=report(6,1,P,P0)
    print('(6,1) H=H_*, centres fixed, t',mp.nstr(t,3),'shift/t^2',mp.nstr(mu,8),'length error',mp.nstr(e,3),'nonmember change',mp.nstr(m,4),'centre distance change',mp.nstr(dist(P,12,13)-dist(P0,12,13),3))
s,c,a,b,H=data(4,1); X,Y,xx,M=wave(4,1,H); mx=-9
for _ in range(20000):
    t=mpf(10)**random.uniform(-4,-1.5); u=[random.gauss(0,1)*random.choice([0,1,t]) for _ in range(8)]
    p=[a_+t*b_ for a_,b_ in zip(X,u[:4])];q=[a_+t*b_ for a_,b_ in zip(Y,u[4:])]
    mp.dps=30; mx=max(mx,closure(4,1,H,p,q,t,mpf(0))/t**4); mp.dps=60
print('(4,1) H=H_*, centres fixed: largest closure/t^4 in 20000 samples near the null wave',mp.nstr(mx,6),'(predicted sup',mp.nstr(-0.066352299*4/c,6),')')
