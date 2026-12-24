# INDEPENDENT CHECKER: n = 2, gamma = 0 (mu = 1), nontrivial solutions are nondegenerate. Own polynomial arithmetic, exact Fractions.
# Variables: R = rho F- , z = sigma, Y = F+/F-, k = beta L, b = beta; rho F = R(1+Y).
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
import random
from exactdata import load,poly,mult
from fractions import Fraction as Fr
o=load('uniq2.json');E,J,d,a=[poly(o[q]) for q in 'EJda']
def add(*L):
    s={}
    for c,p in L:
        for e,v in p.items(): s[e]=s.get(e,0)+c*v
    return {e:v for e,v in s.items() if v}
def mul(p,q):
    s={}
    for e,v in p.items():
        for f,w in q.items(): t=(e[0]+f[0],e[1]+f[1],e[2]+f[2],e[3]+f[3]);s[t]=s.get(t,0)+v*w
    return {e:v for e,v in s.items() if v}
def dif(p,i):
    s={}
    for e,v in p.items():
        if e[i]: t=list(e);t[i]-=1;s[tuple(t)]=v*e[i]
    return s
one={(0,0,0,0):1};x=[{tuple(int(i==j) for j in range(4)):1} for i in range(4)];R_,Z,Y_,K=x
lin=lambda c0,*t:add((c0,one),*t)
# (1) signs
assert min(a.values())>0                                   # a > 0 at positive arguments
h=add((1,a),(1,mul(K,d)))                                  # with d b + a = 0:  h = -d (b-k) > 0
# (2) J is the Jacobian of (E, b^ = -a/d) in (Y,k) at fixed rho F, up to a positive factor and d^2
DY=lambda f:add((1,dif(f,2)),(1,mul(Y_,dif(f,2))),(-1,mul(R_,dif(f,0))))   # (1+Y) d/dY at fixed R(1+Y)
DK=lambda f:dif(f,3)
NY=add((1,mul(DY(a),d)),(-1,mul(a,DY(d))));NK=add((1,mul(DK(a),d)),(-1,mul(a,DK(d))))   # = -d^2 * derivatives of b^
Jf=add((1,mul(NY,DK(E))),(-1,mul(NK,DY(E))))
fac=dict(k=K,z2=lin(2,(1,Z)),f1=lin(3,(2,K),(2,Z)),f2=lin(3,(2,mul(Y_,R_)),(2,R_),(2,Z)),f3=lin(3,(1,mul(Y_,R_)),(1,K),(1,R_),(2,Z)),R=R_,Y=Y_,Y1=lin(1,(1,Y_)),f4=lin(3,(2,K),(2,R_),(2,Z)),z1=lin(1,(1,Z)))
random.seed(7);pt=[Fr(random.randint(2,99),random.randint(2,97)) for _ in range(4)];ev=lambda p,x:sum(v*x[0]**e[0]*x[1]**e[1]*x[2]**e[2]*x[3]**e[3] for e,v in p.items())
ratio=ev(Jf,pt)/ev(J,pt)
import itertools
found=None
for ex in itertools.product(range(3),repeat=len(fac)):
    q=Fr(1)
    for e,p in zip(ex,fac.values()): q*=ev(p,pt)**e
    if q==ratio: found=ex;break
assert found is not None;P=J
for e,p in zip(found,fac.values()):
    for _ in range(e): P=mul(P,p)
assert P==Jf;print('J_full = J *',{n:e for n,e in zip(fac,found) if e})
# (3) certificate: J + lam E + m1 d - m2 h - m3 d^2 + m4 d h - m5 h^2 has coefficients >= 0, m_i >= 0  =>  J > 0 when E = 0, d < 0, h > 0
G=dict(J=J,E=E,d=d,h=add((-1,h)),dd=add((-1,mul(d,d))),dh=mul(d,h),hh=add((-1,mul(h,h))));S={};cnt={}
for (nm,m),l in mult(o['lam'],True).items():
    assert isinstance(l,Fr) and min(m)>=0
    if nm!='E': assert l>0
    if nm=='J': assert m==(0,0,0,0) and l==1
    cnt[nm]=cnt.get(nm,0)+1
    for e,v in G[nm].items(): t=tuple(p+q for p,q in zip(e,m));S[t]=S.get(t,0)+l*v
assert cnt['J']==1 and min(S.values())>=0 and any(v>0 and e[1]==0 for e,v in S.items())
print('certificate ok; multiplier terms',cnt,'positive coefficients',sum(v>0 for v in S.values()),'zero',sum(v==0 for v in S.values()))
# (4) link with the model at random exact points
def det(M):
    M=[list(map(Fr,r)) for r in M];n=len(M);s=Fr(1)
    for i in range(n):
        p=next((j for j in range(i,n) if M[j][i]!=0),None)
        if p is None: return Fr(0)
        if p!=i: M[i],M[p]=M[p],M[i];s=-s
        s*=M[i][i]
        for j in range(i+1,n):
            f=M[j][i]/M[i][i]
            if f: M[j]=[u-f*w for u,w in zip(M[j],M[i])]
    return s
prs=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)];key=lambda i,j:prs.index((min(i,j),max(i,j)))
def rows(R,z,b,Y,k):
    r=R*(1+Y);s=1+z;V=[[-r,s,s],[R,-(s+k),0],[R*Y,k,-(s+b)]];out=[]    # x' = V x, x(0) = e0 ; moments m_ij = int e^{-a} x_i x_j
    for i,j in prs:
        w=[Fr(0)]*7;w[key(i,j)]+=1;w[6]=Fr(int((i,j)==(0,0)))
        for l in range(3): w[key(l,j)]-=V[i][l];w[key(i,l)]-=V[j][l]
        out.append(w)
    w=[Fr(0)]*7
    for j in range(3): w[key(0,j)]+=(s+1+r)*(1+Y)
    w[6]=Fr(s+1);out.append(w)                    # Eq1: <x0 p> = F/(1+Y), F = (s+1)/(s+1+r)
    w=[Fr(0)]*7;w[key(1,2)]+=b
    for j in range(3): w[key(1,j)]-=k
    out.append(w);return out                      # Eq2: b <x1 x2> = k <x1 p>
rq=lambda:Fr(random.randint(1,2**61),random.randint(1,2**61))
for t in range(5):
    R,z,Y,k,b=[rq() for _ in range(5)];q=(R,z,Y,k);W=rows(R,z,b,Y,k);dv,av=ev(d,q),ev(a,q)
    assert det([W[i] for i in(0,1,3,4,5,6,7)])==-R*(2*b+2*z+3)*(dv*b+av)
    b=-av/dv;W=rows(R,z,b,Y,k)
    m=det([W[i] for i in(0,1,2,3,4,5,7)]);v=R*(z+2)*k*(2*k+2*z+3)*(Y*R+k+R+2*z+3)*(2*k+2*R+2*z+3)*(2*Y*R+2*R+2*z+3)*ev(E,q)/dv**3
    assert m in(v,-v) and m!=0
print('link identities ok at 5 random exact points')
# (5) R0 = 1 is crossed with nonzero speed in beta: det(I-A(0)) = (B2 b^2+B1 b+B0)/positive; B0 > 0, and B2 >= 0 implies B1 > 0
B2=lambda r,z:-(4*z*z+10*z+6)*r*r-(4*z**3+18*z*z+26*z+12)*r+(2*z**3+11*z*z+20*z+12)
B1=lambda r,z:-(4*z*z+12*z+8)*r**3-(12*z**3+52*z*z+71*z+30)*r*r-(8*z**4+42*z**3+73*z*z+42*z)*r+6*z**4+43*z**3+115*z*z+136*z+60
B0=lambda r,z:2*r**3*z**2+8*r**3*z+8*r**3+8*r**2*z**3+45*r**2*z**2+84*r**2*z+52*r**2+10*r*z**4+73*r*z**3+199*r*z**2+240*r*z+108*r+4*z**5+36*z**4+129*z**3+230*z**2+204*z+72
from check_nonexist import At
for t in range(4):
    r,z,b=rq(),rq(),rq();A=At(r,1+z,b,Fr(0),Fr(1));D0=(b+z+2)*(z+2)*(r+z+2)*(b+r+2*z+3)*(2*r+2*z+3)
    assert ((1-A[0])*(1-A[3])-A[1]*A[2])*D0==B2(r,z)*b*b+B1(r,z)*b+B0(r,z)
# B2 >= 0 => r <= r1 = P/Q ; B1 decreasing in r ; Q^3 B1(P/Q,z) as polynomial in z has positive coefficients
def pm(p,q):
    s=[0]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        for j,w in enumerate(q): s[i+j]+=u*w
    return s
def pa(*L):
    n=max(map(len,L));return [sum(p[i] if i<len(p) else 0 for p in L) for i in range(n)]
Pn,Q=[12,20,11,2],[12,26,18,4];neg=lambda p:[-u for u in p]
W=pa(pm([60,136,115,43,6],pm(Q,pm(Q,Q))),neg(pm([0,42,73,42,8],pm(Pn,pm(Q,Q)))),neg(pm([30,71,52,12],pm(Pn,pm(Pn,Q)))),neg(pm([8,12,4],pm(Pn,pm(Pn,Pn)))))
print('Q^3 B1(r1) coefficients',W);assert min(W)>0
print('ALL OK')
