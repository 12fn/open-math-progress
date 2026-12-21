import sympy as s
u,D,v=s.symbols('u D v')
P=D**3+4*39*38*D**2+(8*39*u*u-4*39**2*(2*u**2-34*u+360))*D+16*39**2*u**3
L=u*u-36*u+360
for f in [P.subs(D,L),P.subs(D,u*u),P.diff(D).subs(D,L),P.diff(D).subs(D,u*u)]:
 print(s.factor(f),s.nroots(f))
for i in range(4,13):
 f=s.cancel(P.subs(D,i*u)/u)
 print(i,f,s.nroots(f),s.nroots(L-i*u))
