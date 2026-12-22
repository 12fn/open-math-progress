"""Referee's own symbolic re-derivation for timing.md (16)-(23). Starts from defining formulas; no author code read."""
import sympy as sp
b,r=sp.symbols('b r',positive=True); a=1-b
D0,K,X,Y,L,t=sp.symbols('D0 K X Y L t')
Q=a*(1-r); g=L+a
# moments under b e^{-b t}: E e^{-k t}=b/(b+k)
m=lambda k:b/(b+k)
# affine sections beyond s: F0'=D0 per unit belief, D(y)=Ds-K(p-Q), Ds=a+Y
Ds=a+Y
# corner good equation: X=a(1-g)/b-a+E[S(s+t,s+t)-S(s,s)], j=a r(1-w)
w=sp.symbols('w'); j=a*r*(1-w)
dS=sp.expand(D0*j+(Q+j)*(Ds-K*j)-Q*Ds)
mom=lambda e:sum(co*m(k[0]) for k,co in sp.Poly(sp.expand(e),w).terms())
eq18=X-(a*(1-g)/b-a+mom(dS))
# W: slope wrt younger belief of B at (s,s) from the left: E[e^{-t}(D0-p(s+t)K)]-(D0-QK) = -W
W=-(mom(w*(D0-a*(1-r*w)*K))-(D0-Q*K))
assert sp.simplify(W-((D0-a*K)/(1+b)+2*a*r*K/(2+b)))==0
Bp_s=-a*r*W
eq17=L-(X+r*(Ds+D0-Q*K))
# derivative of (16) at v=0+: w'(0)=-w'(s)+aL-aB'(s)-a r D'(0), D'(0)=r(X-B'(s))
wp=lambda B,D:a*(g-B-r*D)
Dp0=r*(X-Bp_s)
eq19=wp(a+Y,D0)-(-wp(X+a,Ds)+a*L-a*Bp_s-a*r*Dp0)
sol=sp.solve([sp.together(eq17),sp.together(eq18),sp.together(eq19.subs(D0,D0))],[X,Y,L],dict=True)[0]
# constraint D0=a+rX is NOT yet used above (kept D0 free) -> authors use it inside (19),(20)
eqs=[e.subs(X,(D0-a)/r) for e in (eq17,eq18,eq19)]
s2=sp.solve(eqs[:2],[Y,L],dict=True)[0]
res=sp.together(eqs[2].subs(s2))
# authors' (20)
x=-X/a
E=1+b-a*r**2*(1-r)
eq20=E*x-(r*(2*D0-a*(1-r**2)*(K+r*W))+2*a*b*r**2*K/(2+b))
c20=sp.together(eq20.subs(X,(D0-a)/r))
print('ratio of residuals (must be free of D0,K):',sp.factor(sp.simplify(res/c20)))
# N=(1-Q)M  -> (22)
xx=sp.symbols('x')
Dp=r*(-a*xx-Bp_s)
M=D0/a+K-Dp/a; N=(D0-Q*K)/a+r*K+W
eq22=(1-r)*(D0-(1+b)*K)+W+r*(b+a*r)*(r*W-xx)
print('(22):',sp.simplify(N-(1-Q)*M-eq22))
# linear forms
xl=(r*(2*D0-a*(1-r**2)*(K+r*W))+2*a*b*r**2*K/(2+b))/E
T=(1+b)*(2+b)
R1=sp.Poly(sp.expand(sp.cancel(sp.together(E*T*eq22.subs(xx,xl)))),D0,K)
R2=sp.Poly(sp.expand(sp.cancel(sp.together(E*T*((2+b)*D0-T*K+b*a*(D0+a*r*xl))))),D0,K)
f0,f1=R1.coeff_monomial(D0),R1.coeff_monomial(K); h0,h1=R2.coeff_monomial(D0),R2.coeff_monomial(K)
B,Rr=sp.symbols('B R')
for nm,P in(('-f1',-f1),('-h1',-h1),('det',f1*h0-f0*h1)):
    P=sp.Poly(sp.expand(P),b,r); d=P.degree(b),P.degree(r)
    q=sp.Poly(sp.expand(sum(co*B**i*(1+B)**(d[0]-i)*Rr**k*(1+Rr)**(d[1]-k) for (i,k),co in P.terms())),B,Rr)
    co=q.coeffs(); print(nm,'deg',d,'nonzero',len(co),'min',min(co),'sum',sum(co))
