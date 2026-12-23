# Exact check (sympy) of Theorem A in the scaled variables X, Y, Z of Section 2 of proof.md (identities (1), (2), (3)), plus altered-input tests.
from sympy import *
s,b,q=symbols('sigma beta q',positive=True); X,Y,Z=symbols('X Y Z')
f=(s*(Y-X),(q+1)*X-Y-q*X*Z,b*(X*Y-Z))
L=lambda V,f=f: diff(V,X)*f[0]+diff(V,Y)*f[1]+diff(V,Z)*f[2]
th=(s-1)*(2*s-b)/(b*(s+1)); W=1-Z; phi=X**2-1+2*s/b*(1-Z)
# goal: 1-X^2 Z - (1-th)W^2 - (s-1)/(s+1) W phi = L V ; V found by linear algebra over Q(s,b,q)
goal=1-X**2*Z-(1-th)*W**2-(s-1)/(s+1)*W*phi
mon=[X**2,X*Y,Y**2,Z,Z**2,X**4,X**2*Z]; c=symbols('c0:7')
V=sum(a*m for a,m in zip(c,mon))
sol=solve(Poly(together(expand(L(V)-goal)).as_numer_denom()[0],X,Y,Z).coeffs(),c,dict=True)
assert len(sol)==1; V=V.subs(sol[0]).subs({k:0 for k in c})
V=sum(factor(Poly(V,X,Y,Z).coeff_monomial(m))*m for m in mon)
print('V =',V)
assert simplify(expand(L(V)-goal))==0; print('identity (A) OK')
assert factor(1-th - 2*s*(b+1-s)/(b*(s+1)))==0; print('1-theta = 2 sigma (beta+1-sigma)/(beta(sigma+1)) OK')
assert expand(L(phi)+2*s*phi-2*s*(2*s-b)/b*W)==0; print("phi' + 2 sigma phi = (2 sigma(2 sigma-beta)/beta) W OK")
rH=s*(s+b+3)/(s-b-1)
assert simplify(b*(rH+s)-2*s*b*(s+1)/(s-b-1))==0; print('omega_H^2 OK')
lam=symbols('lam'); J=Matrix(f).jacobian([X,Y,Z]).subs({X:1,Y:1,Z:1}); w2=b*(rH+s)
cp=expand((lam*eye(3)-J).det()).subs(q,rH-1); assert simplify(rem(cp,lam**2+w2,lam))==0; print('omega_H is the Hopf frequency OK')
# altered inputs must fail
for nm,g in {'Y-coef':(f[0],(q+1)*X-2*Y-q*X*Z,f[2]),'beta':(f[0],f[1],b*X*Y-2*b*Z)}.items():
    assert simplify(expand(L(V,g)-goal))!=0
T2=1-X**2*Z-(2*s*W**2-(s-1)*W*(1-X**2))/(s+1)
assert simplify(expand(goal-T2))==0; print('goal is beta-free: (s+1)(1-X^2Z) - 2 s W^2 + (s-1) W (1-X^2), over s+1')
assert simplify(expand(L(V)-goal.subs(s,s+1)))!=0
for m in (X**2,X*Y,Y**2,Z,Z**2): assert simplify(expand(L(V+m/7)-goal))!=0
print('altered inputs rejected')
# Explicit certificate used in Theorem A
a=(s-1)/(s+1); V1=V+a**2*phi**2/(4*s)
S=(a*phi+(1-th)/2*W)**2+(1-th)*(3+th)/4*W**2
assert simplify(expand(1-X**2*Z-L(V1)-S))==0; print('certificate 1-X^2Z-LV1 = square + (1-th)(3+th)/4 W^2 OK')
assert simplify(expand(1-X**2*Z-L(V+a**2*phi**2/(3*s))-S))!=0; assert simplify(expand(1-X**2*Z-L(V1)-S.subs(s,s+1)))!=0; print('altered certificate rejected')
print('V1 =',factor(V1))
