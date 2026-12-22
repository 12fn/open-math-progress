"""Referee code. Symbolic checks of proof.md sections 2,3,5,6."""
import sympy as sp
a,b,U,K,x,G,r=sp.symbols('a b U K x G r',positive=True); d=1-a
for e in (1,-1):
    P=a*(U*(K-e)+2*K*d)*(U*(K+e)+2*K*(K**2-d))-b*(K**2-1)*((U-e*d*K)**2-a*K**2*(K**2-d))
    T=K-e; Gg=sp.Integer(e)/T; rr=U/T**2; L=1+2*Gg+a*Gg**2
    Phi=(rr+2*Gg**2*(1+Gg)*d)*((1+2*Gg)*rr+2*(1+Gg)*L)-b*(1+2*Gg)/a*(rr**2-2*Gg*(1+Gg)*d*rr+(1+Gg)**2*(Gg**2*d-a*(1+Gg)**2))
    print(e,'P = a T^6 Phi:',sp.simplify(sp.together(P-a*T**6*Phi))==0)
    ex=a*b*K**6+(4*a*d-b+2*a*U)*K**4+2*e*(b*d-a)*U*K**3+(d*(b-4*a*d)-(b-a)*U**2)*K**2+2*e*d*(2*a-b)*U*K+(b-a)*U**2
    print(e,'expansion:',sp.expand(P-ex)==0)
    R=sp.Poly(sp.expand(P.subs(K,1+x)),x).all_coeffs()[::-1]
    print(e,'p6,p5:',sp.factor(R[6]),sp.factor(R[5]),' p4:',sp.expand(R[4]-(15*a*b+4*a*d-b+2*a*U))==0)
    print(e,'p0 factor',sp.factor(R[0]))
    if e==-1:
        print('p3',sp.expand(R[3]-(20*a*b+16*a*d-4*b+(10*a-2*b*d)*U))==0,'2p2-p1',sp.expand(2*R[2]-R[1]-(8*(3*a*b+4*a*d-b)+(26*a-4*a**2-8*b*d)*U))==0)
        f=P/(K**2*(K**2-1))
        pf=a*b*K**2+d*(4*a-b)+2*a*U-(b-a)*U**2/K**2+2*d*(2*a-b)*U/K+2*a**2*(d+U)/(K-1)-2*a*d*(a+U)/(K+1)
        print('partial fractions',sp.simplify(f-pf)==0)
        lhs=sp.diff(K**3*sp.diff(pf,K)/2,K)
        rhs=4*a*b*K**3+d*(b-2*a)*U-a**2*(d+U)*K**2*(K-3)/(K-1)**3+a*d*(a+U)*K**2*(K+3)/(K+1)**3
        print('derivative',sp.simplify(lhs-rhs)==0)
# critical coefficient
s,x,S,X=sp.symbols('s x S X',positive=True); z=s+x; d=1-s**2; tau=x/s
def Q(C,u):
    A2=sp.Rational(3,2)-u+u**2/2;B2=sp.Rational(3,2)-u/2+u**2/4;W=3*(1-u)/2;Y2=sp.Rational(3,2)-2*u+u**2
    return C*B2-W+C/(2*d)*(C**2*A2-2*C*W+Y2)+C*tau*(u+u**2)+(1+2*C**2)*tau/(2*d)*((C-1)*u+(C+2)*u**2)+3*C*(3+2*C**2)*tau**2/(4*d)*u**2
us=s*(1+z)/(z*(1-x));uc=s*(1-z)/(z*(1+x)); J0=2*x*(2+s*x)**2/(d*(1-x**2)**2)
poly=sp.factor(sp.together(Q(-s,us)-Q(s,uc)+J0)*2*d*z**2*(1-x**2)**2/x)
wanted=16*s**2+(30*s-10*s**3+s**5)*x+(12-28*s**2-10*s**4)*x**2-(10*s+29*s**3+3*s**5)*x**3+(4-24*s**2-6*s**4)*x**4-(12*s+3*s**3)*x**5
print('quartic certificate identity',sp.expand(sp.cancel(poly)-wanted)==0)
H2=d*tau; De=us/(1-s)-uc/(1+s); print('J0',sp.simplify(H2/(2*s)*De**2-J0)==0)
low=0
for (i,j),c in sp.Poly(wanted,s,x).terms():
    if c>0 and i+j>2: continue
    k=2 if c>0 else (i+j)
    low+=c*S**i*X**j*(S+X)**(8-i-j)
print('coefs',[sp.Poly(sp.expand(low),S,X).coeff_monomial(S**(8-j)*X**j) for j in range(9)])
pt=sp.lambdify((s,x),wanted); import numpy as np
g=np.linspace(1e-4,1,1500); SS,XX=np.meshgrid(g,g); m=SS+XX<=1; print('min of poly/z^2 on triangle',(pt(SS,XX)/(SS+XX)**2)[m].min())
