"""Checks for section 6 of proof.md (four workers) and the exact extra cycles (section 7). Exact arithmetic unless a line says float."""
import sys, random
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as F
import sympy as sp, numpy as np
from scipy.optimize import linprog
from check_model import nxt, one_item, schur, settles, rnd, fixed, dist, trunc
a,b,c,x,y=sp.symbols('a b c x y')
def symbols_ok():
    C=lambda j:sp.chebyshevt(abs(j),x); P=[1,a,b,c]; X=(y-1)/2
    m=[]
    for l in (1,2,3):
        k,r=sp.div(sp.Poly(sp.expand(sum(P[i]*(C(i)-C(i-l)) for i in range(4))),x),sp.Poly(1-x,x)); assert r.is_zero; m.append(sp.expand(k.as_expr().subs(x,X)))
    assert sp.expand(m[0]-(1-a+c+(c-b)*y-c*y**2))==0 and sp.expand(m[1]-(1-b+c+(1-b)*y-c*y**2))==0
    global MF; MF=sp.lambdify((a,b,c,y),m,'numpy')
    assert sp.expand(m[2]-y*(m[1]-m[0]))==0 and sp.expand(m[2]-((1-c)*y**2+(a-b)*y))==0
    q=1-a; s=sum(P[i]*(C(i)-q*C(i-1)-C(i+1)+q*C(i)) for i in range(4))
    k,r=sp.div(sp.Poly(sp.expand(s),x),sp.Poly(1-x,x)); assert r.is_zero; K=sp.expand(k.as_expr())
    u=a+2*x
    assert sp.expand(K.subs(b,1)-(u**2+c*((4*x**2-3+a)*u+a*(2-a))))==0
    assert sp.expand(K.subs({b:a,c:0})-(2*a**2-3*a+2+4*a*x**2+2*a*(1+a)*x))==0
    assert sp.expand(4*a**2*(1+a)**2-16*a*(2*a**2-3*a+2)-4*a*(a-1)*(a**2-5*a+8))==0
    assert sp.expand(K.subs({b:a,c:a})-((1-a)*(2-a)+4*a*x*(2*x**2+(1+a)*x-(1-a))))==0
    assert sp.degree(K,b)==1 and sp.degree(K,c)==1 and sp.expand(sp.diff(K,b,c))==0
    print('symbol identities ok; K(x) =',sp.collect(K,x)); return K
def recurrence():
    random.seed(1); used=0; branch={'0':0,'(1-a)T':0,'linear':0}
    for _ in range(300):
        v=[random.randint(1,30) for _ in range(4)]
        if not(v[0]<v[3] and v[0]<=min(v[1],v[2])): continue
        r=[F(p,v[3]) for p in v]; z=rnd(4); Ts=[]
        for k in range(14): t,z=nxt(v,z); Ts.append(t*v[3])
        used+=1
        for k in range(2,13):
            three=dict(zip(branch,(F(0),(1-r[2])*Ts[k],1-r[2]*Ts[k]-r[1]*Ts[k-1]-r[0]*Ts[k-2]))); m=max(three.values()); assert Ts[k+1]==m
            for w,q in three.items(): branch[w]+=q==m
    assert used>=80 and min(branch.values())>=20,(used,branch)
    print('recurrence (9) ok on',used,'lines; the maximum was taken by',branch)
def multipliers():
    rng=np.random.default_rng(5); Y=np.linspace(-1,3,301); n=0; yes=no=0
    while n<3000:                                      # float
        C=rng.uniform(0,1);B=rng.uniform(0,2);A=rng.uniform(0,2.2)
        if rng.uniform()<.4: B=1-C*C+A*C-10**rng.uniform(-6,-1)
        if not(C<1 and A+C<1+B and abs(B-A*C)<1-C*C): continue
        M=np.array(MF(A,B,C,Y)).T
        q=linprog([0,0,0,-1],A_ub=np.c_[-M,np.ones(len(Y))],b_ub=np.zeros(len(Y)),A_eq=[[1,1,1,0]],b_eq=[1],bounds=[(0,None)]*3+[(None,None)])
        assert q.status==0 and np.isfinite(M).all() and np.isfinite(q.x).all(); d=1+C-min(A,B)
        if abs(d)>1e-6: assert (q.x[-1]>1e-12)==(d>0),(A,B,C,q.x); yes+=d>0; no+=d<0
        n+=1
    assert min(yes,no)>=100,(yes,no)
    print('float: good multipliers exist exactly when min(v2,v3)<v1+v4, 3000 lines incl. near the edge:',yes,'with,',no,'without')
def runs():
    random.seed(8); n=0; worst=0; nA=nB=0
    while n<120:
        N=random.randint(5,40); v=[random.randint(1,N-1),random.randint(1,2*N),random.randint(1,2*N),N]; r=[F(p,N) for p in v]
        A=r[2]>=1 and r[1]>=r[0] and min(r[1],r[2])<r[0]+1; Bc=r[2]<r[1]<=1 and 9*r[0]<=8*r[2]
        if not(A or Bc) or not schur(v): continue
        if min(1-r[0]**2-abs(r[1]-r[2]*r[0]),1+r[1]-r[2]-r[0])<F(1,60): continue
        s=settles(v,rnd(4)); assert s is not None; worst=max(worst,s); n+=1; nA+=A; nB+=Bc
    assert min(nA,nB)>=20,(nA,nB); print('120 random lines run to balance (event simulator):',nA,'of Theorem 10,',nB,'of Theorem 11, slowest',worst)
def cubic(K):
    f=sp.lambdify((a,b,c,x),K,'numpy'); rng=np.random.default_rng(6); X=np.linspace(-1,1,401); lo=9
    for _ in range(20000):
        A=rng.uniform(0,1);B=A+(1-A)*rng.choice([0,1,rng.uniform()]);C=8*A/9*rng.choice([1,rng.uniform()]); val=f(A,B,C,X); assert np.isfinite(val).all(); lo=min(lo,val.min())
    assert 0<lo<.01,('smallest value of K',lo); print('float: K>0 for v1<=(8/9)v3, v3<=v2<=v4, smallest value seen %.1e'%lo)
def cycles():
    ex=[((16,32,18,31),4,F(1454810,1467707),('0','35152/727405','154128/727405','407082/727405'),'.B.. .B.. .... ....'),
        ((33,28,4,48),5,F(2102960,2103721),('0','27951/105148','13552/26287','15631/26287'),'.... .B.. .B.. .... ....'),
        ((4,1,9,8,10),3,F(405,416),('0','8/135','7/45','37/135','5/9'),'B.... B.... .....'),
        ((8,1,38,38,40),3,F(2343,2375),('0','41/781','41/781','393/781','541/781'),'B.... ..... B....')]
    for v,p,ratio,st,pattern in ex:
        n=len(v); st=tuple(map(F,st)); assert schur(v); r=[F(q,v[-1]) for q in v]; z=st; tot=F(0); pts=[]; marg=9; seen=[]
        M=[[F(int(i==j)) for j in range(n)] for i in range(n)]
        for _ in range(p):
            assert z not in pts; pts.append(z); t,yy=one_item(v,z); assert t>0; T=t*v[-1]; tot+=t; Y=[None]*n; Y[-1]=[F(0)]*n; w=''
            for i in range(n-2,-1,-1):
                d=yy[i+1]-(z[i]+r[i]*T); assert d!=0; marg=min(marg,abs(d))      # strict: same pattern nearby
                Y[i]=Y[i+1] if d<0 else [M[i][j]-r[i]*M[-1][j] for j in range(n)]; w=('B' if d<0 else '.')+w
            M=[[F(0)]*n]+Y[:-1]; z=(F(0),)+tuple(yy[:-1]); seen.append(w+'.'); print('   ',v,'item',len(pts),'time',t,'blocked:',w)
        assert z==st and F(p)/tot/sum(v)==ratio<1,F(p)/tot/sum(v)
        assert ' '.join(seen)==pattern,seen
        Q=M; k=1
        while max(sum(abs(e) for e in row) for row in Q)>=1:
            Q=[[sum(Q[i][l]*Q[l][j] for l in range(n)) for j in range(n)] for i in range(n)]; k*=2; assert k<4096
        print(v,'passes the root test; exact cycle, period',p,'ratio',ratio,'%.5f'%float(ratio),'strict margin %.1e;'%float(marg),'return map^%d has norm < 1: attracting'%k)
if __name__=='__main__':
    K=symbols_ok(); recurrence(); multipliers(); cubic(K); cycles(); runs(); print('ALL OK')
