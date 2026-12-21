import sympy as s
u,v,b,c=s.symbols('u v b c')
r=v+78
Y=10*r*r+c*c*v*v
Q=u*u-(36+v)*u+36*Y/r**2
T=(u-v)*(r*u-1404)**2-36*b*b*v*v*u
R=s.rem(T,Q,u).expand().collect(u).simplify()
print('R',R)
A=s.factor(R.coeff(u)) if not R.is_Add else s.factor(R.diff(u))
A=s.factor(R.diff(u)/36)
E=s.factor(-R.subs(u,0)/36)
print('A',A,'E',E)
for B,C in [(2,s.Rational(323,20)),(2,s.Rational(807,50)),(s.Rational(9,5),s.Rational(807,50))]:
 d={b:B,c:C}
 p=s.factor((Q.subs(u,E/A)*A*A*r*r).subs(d))
 print(p)
 f=max(s.factor_list(p)[1],key=lambda g:s.degree(g[0],v))[0]
 print(s.nroots(f))
 print(A.subs(d),E.subs(d))
