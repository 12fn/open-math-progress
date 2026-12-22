# Referee: whole two-parameter family. Exact proof of the key inequality + brute force direct from source eq (17)/(23)-type data.
import sympy as sp, mpmath as mp, random
from fractions import Fraction as Fr
u,v,s,t=sp.symbols('u v s t')
# exact: on q=uv>=1/3 in the box, 8-H>0 except (1/3,1). Independent route: at fixed q, 4H(s)=(s^3-3qs)/q^3+3s
q=sp.Symbol('q',positive=True)
g=(s**3-3*q*s)/q**3+3*s
print('4H in (s,q) ok:',sp.simplify(g.subs({s:u+v,q:u*v})-(u**-3+v**-3+3*u+3*v))==0)
# convex in s>0, so max over s in [2sqrt q,1+q] is at an end
e1=sp.factor(sp.together(32-g.subs(s,1+q))); print('32-4H at s=1+q :',e1)
w=sp.Symbol('w',positive=True); e2=sp.factor(sp.together((32-g.subs(s,2*w)).subs(q,w**2))); print('32-4H at s=2sqrt q, w=sqrt q:',e2)
n1=sp.numer(e1); print(' roots(q) end1',[sp.N(r,8) for r in sp.Poly(n1,q).nroots()]); print(' roots(w) end2',[sp.N(r,8) for r in sp.Poly(sp.numer(e2),w).nroots()], '1/sqrt3=',sp.N(1/sp.sqrt(3)))
# brute force with 50 digits in (eps,x0) using eq (17) and sigma', sigma''
mp.mp.dps=50
def curv(eps,x,b,gamfac=1):
    a=mp.mpf(x);m1=mp.mpf(1);m2=1+mp.mpf(eps)
    f1,f2=1-2*m1/a,1-2*m2/a; g1,g2=2*m1/a**2,2*m2/a**2; h1,h2=-4*m1/a**3,-4*m2/a**3
    pi=mp.pi; s0=-(mp.sqrt(f1)+mp.sqrt(f2))/(4*pi*a)
    p0=(g1/(2*mp.sqrt(f1))+g2/(2*mp.sqrt(f2)))/(8*pi)*1-s0/2
    s1=-2/a*(p0+s0); s2=2/a*(3/a*(p0+s0)-(b*s1-gamfac/(pi*a*a)))
    k=2*pi*a*s0; k1=2*pi*(s0+a*s1); k2=2*pi*(2*s1+a*s2)
    d,d1,d2=f1-f2,g1-g2,h1-h2       # V=1/2[(f1+f2)/2-(d/(4k))^2-k^2]
    y=d/(4*k); y1=(d1-4*k1*y)/(4*k); y2=(d2-4*k2*y-8*k1*y1)/(4*k)
    return ((h1+h2)/2-2*(y1**2+y*y2)-2*(k1**2+k*k2))/2, s1, s0
random.seed(5); bad=0; worst=mp.inf; w0=None; formula=0
N=20000
for _ in range(N):
    c=random.random()
    eps=-1 if c<.15 else (0 if c<.25 else (-1+10**random.uniform(-9,0) if c<.6 else 10**random.uniform(-3,6)))
    out=2*max(1,1+mp.mpf(eps)); x=out*(1+mp.mpf(10)**random.uniform(-8,8))
    if c<.05: x=mp.mpf(9)/4*(1+random.choice([-1,1])*mp.mpf(10)**random.uniform(-9,-1)); eps=-1
    c0=curv(eps,x,0)[0]; sl=curv(eps,x,1)[0]-c0
    # some b>0 with V''>0 iff c0>0 or slope>0 (or c0=0 and slope>0)
    ok=c0>0 or sl>0
    bad+=not ok
    U,W=mp.sqrt(1-2/x),mp.sqrt(1-2*(1+mp.mpf(eps))/x); L=1/U+1/W; H=(U**-3+W**-3+3*U+3*W)/4;D=(L-3*U-3*W)/2
    formula=max(formula,abs(L*x*x*(c0+3*sl)-(8-H+6*D))/(abs(H)+8+6*abs(D)))
print('samples',N,'failures',bad,'max rel. formula error',mp.nstr(formula,3))
print('exception, b=0,1,5,1000:',[mp.nstr(curv(-1,mp.mpf(9)/4,b)[0],3) for b in(0,1,5,1000)])
# along uv=1/3: (8-H) as eps runs; includes eps<-1 to test whether the boundary is sharp
for eps in ['-1.5','-1.05','-1.001','-1','-0.999','-0.5','0','1','10','1e6']:
    e=mp.mpf(eps); x=mp.mpf(3)/8*(3*(2+e)+mp.sqrt(9*e*e+4*e+4)); r=curv(e,x,0); r2=curv(e,x,50)
    print('D=0 eps',eps,'x0',mp.nstr(x,10),"a^2V'' b=0",mp.nstr(x*x*r[0],8),' b=50',mp.nstr(x*x*r2[0],8))
# how large must b be? sizes on the family
def bstar(U,W): 
    U,W=mp.mpf(U),mp.mpf(W); H=(U**-3+W**-3+3*U+3*W)/4;D=(1/U+1/W-3*U-3*W)/2; return (H-8)/(2*D)
print('b* near horizon v=1,u=.01',mp.nstr(bstar('.01',1),8),' 1/(4u^2)=2500;  equal u=v=.01',mp.nstr(bstar('.01','.01'),8))
print('a->inf upper end of interval',mp.nstr(bstar(1-mp.mpf(10)**-12,1-mp.mpf(10)**-12),10))
U=sp.Symbol('u'); print('flat side: b*-5 =',sp.factor(sp.together((1+3*U+9*U**2-U**3)/(4*U**2*(1+U))-5)))
U0=[r for r in sp.Poly(15*U**4-16*U**3-4*U**2+1,U).nroots() if abs(sp.im(r))<1e-12 and 0<sp.re(r)<sp.Rational(577,1000)][0]
print('equal masses: b*=1 at u=',U0,' a/M=',2/(1-U0**2))
# where 0<b<=1 cannot stabilise: need 8-H+2bD<=0 at both b=0+ and b=1
for eps in(-1,0,1):
    lo=2*max(1,1+eps); xs=[lo*(1+mp.mpf(10)**(mp.mpf(k)/200)) for k in range(-600,400)]
    f=[x for x in xs if max(curv(eps,x,0)[0],curv(eps,x,1)[0])<=0]; print('eps',eps,'no stable 0<b<=1 for x0 in',mp.nstr(min(f),6),mp.nstr(max(f),6)) if f else print('eps',eps,'none')
