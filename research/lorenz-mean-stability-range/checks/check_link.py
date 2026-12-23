"""Exact check of the pointwise identity linking 1-X^2 Z to phi for sigma != beta/2 (used in Theorem B)."""
from sympy import *
X,D,W,s,b,q=symbols('X D W s b q')
u=X**2-1; phi=u+2*s/b*W; d=2*s-b
L=lambda f: diff(f,X)*s*D+diff(f,D)*(q*X*W-(s+1)*D)-diff(f,W)*b*(u+X*D+W)
Y,Z=X+D,1-W; p1=L(phi)
V0=(X**2*(q*s+q+2)/(2*q*s)+2*X*Y/q+s*Y**2/q+s*Z**2/b-(3*s+1)*Z/b)/(s+1)
om2=2*s*b*(s+1)/(s-b-1); c=b*(s-b-1)/(2*s*(s+1)*d**2)
c0=symbols('c0')
r=together(1-X**2*Z-c*(om2*phi**2-p1**2)-L(V0+c0*phi**2)); sol=solve(Poly(numer(r),X,D,W).coeffs(),c0,dict=True)
assert len(sol)==1; print('c0 =',factor(sol[0][c0]))
assert simplify(r.subs(sol[0]))==0
assert simplify((1-X**2*Z-c*(om2*phi**2-2*p1**2)-L(V0+c0*phi**2)).subs(sol[0]))!=0   # altered version is rejected
print('link identity exact')
