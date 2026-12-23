#!/usr/bin/env python3
"""Symbolic checks (sympy) used in proof.md, sections 0, 4 and 6.  Run: python check_hopf.py"""
import sympy as sp
s,b,q,X,Y,Z,w=sp.symbols('sigma beta q X Y Z omega',positive=True)
f=[s*(Y-X),(q+1)*X-Y-q*X*Z,b*(X*Y-Z)]
phi=1-X**2*Z; v=[X,Y,Z]; E={X:1,Y:1,Z:1}
assert all(sp.expand(g.subs(E))==0 for g in f)
J=sp.Matrix(3,3,lambda i,j:sp.diff(f[i],v[j]).subs(E))
print('det J =',sp.factor(J.det()))
qH=sp.simplify(s*(s+b+3)/(s-b-1)-1)
lam=sp.symbols('lam')
cp=sp.Poly((lam*sp.eye(3)-J).det(),lam).all_coeffs()        # lam^3+c2 lam^2+c1 lam+c0
c2,c1,c0=cp[1:]
assert sp.simplify((c2*c1-c0).subs(q,qH))==0
print('Routh-Hurwitz equality at r_H: OK; omega^2 =',sp.factor(c1))
# eigenvector for i*omega: xi=(1, 1+i w/s, zeta) from rows 1 and 3
i=sp.I
xi=sp.Matrix([1,1+i*w/s,b*(2+i*w/s)/(b+i*w)])
row2=sp.together((J[1,:]*xi)[0]-i*w*xi[1])
num=sp.expand(sp.numer(row2)); 
def red(e):   # reduce modulo omega^2=c1, q=qH
    e=sp.expand(e); p=sp.Poly(e,w); out=0
    for (k,),c in p.terms(): out+=c*c1**(k//2)*w**(k%2)
    return sp.simplify(sp.expand(out).subs(q,qH))
r=red(num); assert sp.simplify(sp.expand(r))==0; print('centre eigenvector: OK')
g=J.T.LUsolve(sp.Matrix([sp.diff(phi,u) for u in v]).subs(E))
g=sp.simplify(g)
H=sp.zeros(3)
def hess(F): return sp.Matrix(3,3,lambda a,c:sp.diff(F,v[a],v[c]).subs(E))
H=hess(phi)-sum((g[k]*hess(f[k]) for k in range(3)),sp.zeros(3))
xib=sp.Matrix([sp.conjugate(e) for e in xi])
xib=sp.Matrix([1,1-i*w/s,b*(2-i*w/s)/(b-i*w)])
val=sp.together((xib.T*H*xi)[0])
assert sp.simplify(red(sp.numer(val)))==0
print('mean of the quadratic part of S on the centre plane at r_H = 0: OK')
# section 6
Zb,m2,C0,e,m,Om=sp.symbols('Zb m2 C0 e m Omega')
sol=sp.solve([b*Zb-2*s*(Zb-C0), 2*s*(m2-C0*Zb)-b*((1+s)*Zb-s*m2)],[C0,m2],dict=True)[0]
c=(2*s-b)/(b+2)
assert sp.simplify((1+s)*Zb-s*sol[m2]-1-(1-Zb)*(c*Zb-1))==0; print('limit formula (6.1): OK')
p=e-1+m; lm=(s+1)/(b+2)
var=(2*(2*m-1)*p+m*(1-m))/3-p**2
assert sp.simplify(sp.expand(var*6-(3*(1-2*e)*p+(2*m-1)*e+1-m)))==0; print('modulus equation (6.3): OK')
n=1-m; de=-(e**2-2*e*n+n)/(2*m*n)
R=(1-2*e)/p; dR=sp.diff(R,e)*de+sp.diff(R,m)
assert sp.simplify(dR*2*m*n*p**2-((m-n)*e**2+2*n*e-n))==0; print('derivative of R(m): OK')
print('ALL OK')
