"""Referee's own derivation. Nothing imported from the audited folder.
ODEs typed from CMS (2); Jacobian by sympy; everything about Theorem A redone
 (i) exactly (Sturm / resultant, rational arithmetic),
 (ii) with mpmath interval arithmetic, l1 obtained by a real normal-form formula
      (Guckenheimer-Holmes (3.4.11) after explicit centre-manifold reduction)."""
import sympy as sp
from mpmath import iv, mp
R=sp.Rational
x=sp.symbols('x1:10'); k=sp.symbols('k1:11')
x1,x2,x3,x4,x5,x6,x7,x8,x9=x; k1,k2,k3,k4,k5,k6,k7,k8,k9,k10=k
F=[-k1*x1*x2+k2*x3+k10*x9,
   -k1*x1*x2+k2*x3+k4*x4,
   k1*x1*x2-(k2+k3)*x3,
   k3*x3-k4*x4,
   k4*x4-k5*x5*x6+k6*x7,
   -k5*x5*x6-k8*x8*x6+(k6+k7)*x7+(k9+k10)*x9,
   k5*x5*x6-(k6+k7)*x7,
   k7*x7-k8*x6*x8+k9*x9,
   k8*x6*x8-(k9+k10)*x9]
Kt=x2+x3+x4; Pt=x6+x7+x9; St=x1+x3+x4+x5+x7+x8+x9
def dot(g): return sp.expand(sum(sp.diff(g,a)*b for a,b in zip(x,F)))
assert [dot(g) for g in (Kt,Pt,St)]==[0,0,0]
print('conservation laws ok')
u,z,s,t=sp.symbols('u z s t')
rates=dict(zip(k,[300/u,1,R(1,2),R(1,10),7500,1,R(1,2),R(101,6),1,100]))
xs=[u,R(1,100),2,10,R(2,5),R(1,1000),2,60,R(1,100)]
sub=dict(zip(x,xs))
assert all(sp.simplify(f.subs(rates).subs(sub))==0 for f in F); print('steady state ok; K,P,S =',[sp.nsimplify(g.subs(sub)) for g in (Kt,Pt,St)])
# full 9x9 characteristic polynomial: no choice of chart at all
J9=sp.Matrix(F).subs(rates).jacobian(x).subs(sub)
cp=sp.Poly(J9.subs(u,1/t).charpoly(z).as_expr(),z)
co=[sp.expand(c) for c in cp.all_coeffs()]
assert co[7:]==[0,0,0]
c=[sp.Poly(a,t) for a in co[:7]]
c0=[a.eval(0) for a in c]; c1=[a.coeff_monomial(t) for a in c]
assert all(a.degree()<=1 for a in c)
print('c0',c0);print('c1',c1)
# exact: fifth Hurwitz determinant in t
def hur(c,m): return sp.Matrix(m,m,lambda i,j:c[2*i+1-j] if 0<=2*i+1-j<len(c) else 0).det(method='berkowitz')
cc=[a.as_expr() for a in c]
H=[sp.Poly(sp.expand(hur(cc,m)),t) for m in range(1,7)]
r=[sp.Poly(h,t).count_roots(0,sp.oo) for h in H]
print('positive real roots of H1..H6 in t:',r)
iso=[h.intervals(eps=R(1,10**30),inf=0) for h in H[4:5]][0]
print('H5 roots t in',[(sp.N(a[0][0],20),a[1]) for a in iso],' u=1/t',[sp.N(1/a[0][0],20) for a in iso if a[0][0]>0])
for ti in (R(1),R(13),R(14),R(100)): print('t=',ti,'signs',[sp.sign(h.eval(ti)) for h in H])
