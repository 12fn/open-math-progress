import sympy as S
u,D,A,w,z=S.symbols('u D A w z')
j=A-1
L=u**2-4*j*(u-A)
K=D**3+4*w*(w-1)*D**2+(8*w*u*u-4*w*w*(u*u+2*u+L))*D+16*w*w*u**3
q=L**2+2*w*((3*u-2*A-2*j)*L-4*(u-A)*(u-2*j)**2)
for expr in [K.subs(D,L)/q, K.subs(D,u**2),q.subs(u,0),q.subs(u,2*A-1),S.cancel(K.subs({D:A*u,w:4*A})/u)]:
 print(S.factor(expr))
f=S.cancel(K.subs({D:A*u,w:4*A})/u)
dis=S.discriminant(f,u)
print(S.factor(dis),S.factor(dis/A**6),S.expand((dis/A**6).subs(A,z+10)))
print(S.factor((A-2-S.Rational(2,7)*j)*(28*A-1)-27*A*(4*A/7-1)))
print('K at 4A derivative',S.factor(K.diff(D).subs(D,u**2).subs({w:4*A,u:4*A})))
