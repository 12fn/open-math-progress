"""Referee code for the referee's additions, now in ../additions.md."""
import sympy as sp, numpy as np
from math import gcd,sin,pi
s,k,m,t=sp.symbols('s k m t'); d=1-s**2; x=1-s; tau=x/s; H=sp.sqrt(d*tau); h=sp.Symbol('H')
# even n at H_*: X=+-1, strut Y=-X, crossing Y=X. response: constants al (upper), be (lower), centres fixed
al,be=k+m,m-k
def f4(C,Xs,Ys):
    X=t*Xs+t**2*al;Y=t*Ys+t**2*be
    num=C+h*(X-Y)-X*Y
    inv=lambda u:1+u**2/2+sp.Rational(3,8)*u**4
    w=sp.expand(sp.series(sp.expand(num*inv(X)*inv(Y)),t,0,5).removeO()-C)
    # c*(F(C+w)-F(C)), F=-arccos: F'=1/c, F''=C/c^3, F'''=(1+2C^2)/c^5, F''''=C(9+6C^2)/c^7
    ser=w+C/d*w**2/2+(1+2*C**2)/d**2*w**3/6+C*(9+6*C**2)/d**3*w**4/24
    e=sp.expand(ser); return [sp.together(e.coeff(t,j)) for j in range(1,5)]
S=[[sp.S(0)]*4 for _ in range(2)]
for q in (1,-1):
    a=f4(-s,q,-q);b=f4(s,q,q)
    for j in range(4): S[0][j]+=a[j]/2;S[1][j]+=b[j]/2
E=[sp.simplify(sp.expand(sp.expand(S[0][j]-S[1][j]).subs({h**4:H**4,h**3:H**2*h,h**2:H**2}))) for j in range(4)]
print('orders 1..3',E[:3]); q4=sp.expand(E[3])
sol=sp.solve([sp.diff(q4,k),sp.diff(q4,m)],[k,m],dict=True)[0]
top=sp.factor(sp.simplify(sp.simplify(q4.subs(sol)).subs(h,H)))
print('reduced coefficient even n =',top)
print('hessian',sp.simplify(sp.hessian(q4,(k,m))))
for n,v in [(4,1),(6,1),(8,3),(10,3),(12,1),(12,5)]: print(n,v,sp.N(top.subs(s,sp.sin(sp.pi*v/n)),10))
num=sp.numer(top); print('roots in (0,1):',[r for r in sp.Poly(num,s).nroots(n=15) if abs(sp.im(r))<1e-12 and 0<sp.re(r)<1])
# three ranges: smallest n
def C(a,b,U):
    d=1-a; return np.stack([a*b+0*U,0*U,4*a*d-b+2*a*U,2*(b*d-a)*U,d*(b-4*a*d)-(b-a)*U*U,2*d*(2*a-b)*U,(b-a)*U*U],-1)
for n in range(20,53):
    for v in range(1,3):
        if gcd(n,v)>1: continue
        a=sin(pi*v/n)**2;b=sin(pi*(n//2)/n)**2; g=np.linspace(.3,1.6,130001); c=C(a,b,(1-a)/g**2)
        # sign pattern test on dense K grid is slow; use roots
        M=np.zeros((len(c),6,6));M[:,0,:]=-c[:,1:]/c[:,:1];M[:,range(1,6),range(5)]=1; r=np.linalg.eigvals(M)
        q=((np.abs(r.imag)<1e-12)&(r.real>1)).sum(1)>=4
        if q.any() and n<34: print('three ranges n=%d v=%d g in [%.5f, %.5f]'%(n,v,g[q].min(),g[q].max()))
from full_framework import test
print('full framework n=28,g=.734:');
a=sin(pi/28)**2;g=.734;rr=np.roots(C(a,1.,np.array((1-a)/g**2)));rr=sorted(z.real for z in rr if abs(z.imag)<1e-9 and z.real>1);Hh=[(z-1)*g for z in rr];print(Hh)
mid=[Hh[0]/2]+[(p+q)/2 for p,q in zip(Hh,Hh[1:])]+[Hh[-1]*1.5]; print([ '%.2e'%test(28,1,g,z)[0][0] for z in mid])
a=sin(pi/64)**2;print('n=64 min eigenvalue / spoke density at mid ranges',[(z,'%.2e'%test(64,1,2**-.5,z)[0][0]) for z in (.0036,.25,.75,5.,13.,40.)])
