#!/usr/bin/env python3
"""Referee: exact rational / symbolic checks written from the paper's (10), independent of the author's scripts."""
from sympy import *
import random, itertools
random.seed(5)
k,s,R,m=symbols('k s R m',positive=True); X=symbols('p11 p01 p12 t11 t02 t12 p03 t04'); a,b,e,T,Z,W,c,O=X
x=k*k;A=x+1;B=x+4;L1=A**3/x;L2=B**3/x
f=[-s*A*a+s*k/A*T+k/2*(x+3)/A*b*e-3*k/2*(x-5)/A*e*c,-s*b-3*k/4*a*e,-s*B*e-s*k/B*W-k**3/(2*B)*a*b+3*k/2*(x-8)/B*a*c,
 -A*T+R*k*a-k*a*Z-k/2*b*W+3*k/2*W*c,-4*Z+k/2*a*T,-B*W-R*k*e+k/2*b*T-3*k/2*c*T+2*k*e*O,-9*s*c+k/4*a*e,-16*O-k*e*W]
def SV(U,C1,C2,C3,C5,C8,C9):
    C4=(C9+4*(x+3)*C3/A-4*x*C5/B)/6; C10=Rational(3,2)*(C9+4*(x-5)*C3/A-4*(x-8)*C5/B)
    V=C1*Z+C2*O+C3*a**2+C4*b**2+C5*e**2+C8*T**2+2*C8*Z**2+C8*W**2+C9*b*c+C10*c**2+2*C8*O**2
    return U-1-(2*Z+4*O)/R-sum(f[i]*diff(V,X[i]) for i in range(8))
def hess(S,sub):
    P=Poly(expand(S.subs(sub)),*X); assert P.total_degree()<=2
    v=(1,)+X; M=zeros(9)
    for mo,co in P.terms():
        ix=[i+1 for i,d in enumerate(mo) for _ in range(d)]; ix=[0]*(2-len(ix))+ix
        M[ix[0],ix[1]]+=co/2; M[ix[1],ix[0]]+=co/2
    return M
def psd(M):
    M=M.copy(); left=list(range(M.rows))
    while left:
        if any(M[i,i]<0 for i in left): return False
        p=next((i for i in left if M[i,i]>0),None)
        if p is None: return all(M[i,j]==0 for i in left for j in left)
        left.remove(p)
        for i in left:
            q=M[i,p]/M[p,p]
            for j in left: M[i,j]-=q*M[p,j]
    return True
# (A) 8(e), regime R<L1: explicit quadratic V with U=1 (missing from proof.md)
W0=1/(8*R*(L1-R))
def regime1(kv,fr,sv):
    xv=kv*kv; c8=W0
    if (5*xv+11)*(xv+1)**3>=(5*xv-4)*(xv+4)**3:
        c3=A*L1*c8/s;c5=B*L2*c8/s; al=4*(x+3)*c3/A-4*x*c5/B; be=4*(x-5)*c3/A-4*(x-8)*c5/B; c9=9*(al+be)/32
    else:   # u=1, v=1/(r rho)
        c3=A*L1*c8/s; c5=(5*x+11)*B/((5*x-4)*A)*c3; c9=108*c5/(B*(5*x+11))
    Rv=fr*(xv+1)**3/xv
    return psd(hess(SV(1,1/(2*R),1/(4*R),c3,c5,c8,c9),{k:kv,s:sv,R:Rv}))
print('U=1 attained for R<L1:',all(regime1(Rational(kv),Rational(fr),Rational(sv)) for kv in('1/10','1/2','1','6/5','2','5') for fr in('1/10','1/2','99/100') for sv in('1/7','3')))
# at R=L1: test state shows S<0 whenever U=1
st={a:1,T:A**2/k,b:0,c:0,e:0,W:0,Z:0,O:0}; c3,c5,c8,c9=symbols('c3 c5 c8 c9')
print('R=L1,U=1: S at test state =',simplify(SV(1,1/(2*R),1/(4*R),c3,c5,c8,c9).subs(st).subs(R,L1)))
# (B) section 8(d) attainment, exact except n: take U with rational n via U free: check PSD of Q1..Q3 blocks + Q4 formula at random points k<=k'
ok=True
for _ in range(40):
    kv=Rational(random.randint(1,100),100); sv=Rational(random.randint(1,40),10); Rv=((kv**2+1)**3+(kv**2+4)**3)/kv**2/2*Rational(random.randint(101,900),100)
    c8v=Rational(random.randint(1,50),10)/Rv**2; q3=A*L1*c8v/s;q5=B*L2*c8v/s; al=4*(x+3)*q3/A-4*x*q5/B; be=4*(x-5)*q3/A-4*(x-8)*q5/B
    U=1+((1/R+8*c8v*(R-L1))**2+(1/R+8*c8v*(R-L2))**2)/(16*c8v)
    ok&=psd(hess(SV(U,4*(L1-R)*c8v,2*(L2-R)*c8v,q3,q5,c8v,9*(al+be)/32),{k:kv,s:sv,R:Rv}))
print('regime 3 family PSD:',ok)
# (C) section 5 certificate, exactly, with rational r,rho impossible in general -> 60-digit check that S = five squares
import mpmath as mp; mp.mp.dps=60
def sec5(kv,fr,sv):
    kv,sv=mp.mpf(kv),mp.mpf(sv);xv=kv**2;a_,b_=xv+1,xv+4;l1,l2=a_**3/xv,b_**3/xv;r=mp.sqrt((5*xv-4)/(5*xv+11));h=mp.sqrt(l2/l1)
    Rv=mp.mpf(fr)*l1*(mp.mpf(1)/2+h/r-1/(2*r*r)); l=l1/Rv
    g=lambda t:(1+t)/(1+t*t)*(1+t-l*(r+t*h)**2/(r*r+t)); mm=mp.findroot(mp.diff.__get__(g) if False else (lambda t:mp.diff(g,t)),(mp.mpf('1e-9'),1-mp.mpf('1e-9')),solver='anderson',tol=1e-45)
    u=r*(r+mm*h)/(r*r+mm);v=(r+mm*h)/(h*(r*r+mm));P=Rv-l1*u*(2-u);aa=2*(1+mm)/(1+mm**2);bb=mm*aa
    C8=(aa-1)/(8*Rv*P);C5=b_*l2*v*v*C8/sv;C3=(5*xv-4)*a_/((5*xv+11)*b_)*C5;C9=108*C5/(b_*(5*xv+11))
    F=lambdify((k,s,R)+X+(c3,c5,c8,c9)+symbols('U C1 C2'),SV(symbols('U'),symbols('C1'),symbols('C2'),c3,c5,c8,c9),'mpmath')
    U=1+2*g(mm); err=0; S_=a_**2*u/kv; T_=b_**2*v/kv
    for _ in range(12):
        y=[mp.mpf(random.randint(-99,99))/7 for _ in range(8)]
        lhs=F(kv,sv,Rv,*y,C3,C5,C8,C9,U,(1-aa)/(2*Rv),(1-bb)/(4*Rv))
        rhs=2*a_*C8*(S_*y[0]-y[3])**2+2*b_*C8*(T_*y[2]+y[5])**2+20*sv*C5/(b_*(5*xv+11))*(y[1]+27*y[6])**2+16*C8*(y[4]-aa/(16*Rv*C8))**2+64*C8*(y[7]-bb/(32*Rv*C8))**2
        err=max(err,abs(lhs-rhs)/(1+abs(rhs)))
    return mm,U,err
for q in [('2','1.3','1'),('1.1','4','0.2'),('5','1.7','9')]: r_=sec5(*q); print('sec 5',q,mp.nstr(r_[0],10),mp.nstr(r_[1],14),mp.nstr(r_[2],3))
# (D) Galois: k=2,R=147, coefficients rebuilt from g', reduced at degree-one primes of Q(kappa)
r,h,K=symbols('r h K'); l=Rational(125,4)/147; g=(1+m)/(1+m**2)*(1+m-l*(r**2+2*m*K+m**2*h**2)/(r**2+m))
num=Poly(expand(cancel(together(diff(g,m)*(1+m**2)**2*(r**2+m)**2)).subs({r:sqrt(Rational(16,31)),h:sqrt(Rational(8,5))**3})),m)
y=symbols('y'); pats={}
for p in list(primerange(11,200)):
    if p in(31,): continue
    for t in range(1,p):
        if (3875*t*t-8192)%p==0:
            co=[]
            for cc in num.all_coeffs():
                P=Poly(cc,K); assert P.degree()<=1
                co.append(sum(int(z.p)*pow(int(z.q),-1,p)*t**d for (d,),z in P.terms())%p if all(z.q%p for z in P.coeffs()) else None)
            if None in co or co[0]==0: continue
            fl=factor_list(Poly(co,y,modulus=p))[1]
            if all(e_==1 for _,e_ in fl): pats.setdefault(tuple(sorted(g_.degree() for g_,_ in fl)),(p,t))
print('factor patterns',pats)
# (E) 8(b),(c): random strictness and the 1/R coefficient
import math
bad=0
for _ in range(20000):
    x_=1.00639+random.expovariate(.3)+1e-4; r_=math.sqrt((5*x_-4)/(5*x_+11)); h_=((x_+4)/(x_+1))**1.5; Rr=(.5+h_/r_-.5/r_**2)*(1+random.expovariate(.5)+1e-3); L=1/Rr
    gg=lambda t:(1+t)/(1+t*t)*(1+t-L*(r_+t*h_)**2/(r_*r_+t))
    mx=max(gg(i/400) for i in range(1,400)); lam=((2-L*(1+h_*h_))+math.sqrt(L*L*(h_*h_-1)**2+4*(1-L*h_)**2))/2
    # crude grid max of g is below the true maximum by O(1e-5); compare with that slack
    bad+= not mx<lam+0
print('8(b) violations',bad)
