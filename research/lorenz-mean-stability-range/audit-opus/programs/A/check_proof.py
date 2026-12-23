# Referee's symbolic check of every identity used in the proof of Theorem A, and of further ones (original variables).
from sympy import *
s,b,q=symbols('sigma beta q',positive=True); x,y,z=symbols('x y z')
f=(s*(y-x),(q+1)*x-y-x*z,x*y-b*z)
D=lambda V: sum(diff(V,v)*g for v,g in zip((x,y,z),f))
z0=lambda E: simplify(expand(together(E)))==0
def ok(n,E): assert z0(E),n; print('ok',n)
w=q-z; p=x**2-b*q+2*s*w; a=(s-1)/(s+1); e=2*s*(b+1-s)/(s+1)
A=x**2/(2*s)-z; R=(x+s*y)**2/(2*s)+s*w**2/2
goal=b*q**2-x**2*z
ok('A',D(A)-(b*z-x**2)); ok('R',D(R)-w*(x**2+s*b*z)); ok('p',D(p)-(-2*s*p+2*s*(2*s-b)*w))
ok('(1)',goal-D(q*A+R)-(s*b*w**2-(s-1)*b*q*w))
ok('(2)',w*p-D(R)-(s*(b+2)*w**2-(s+1)*b*q*w))
ok('(3)',goal-D(q*A+(1-a)*R)-(e*w**2+a*w*p))
ok('(4)',D(p**2/(4*s))-(-p**2+(2*s-b)*w*p))
ok('a(2s-b)=b-e',a*(2*s-b)-(b-e))
def cert(c): return goal-D(q*A+(1-a)*R+c*p**2/(4*s))
ok('main, one constant',cert(a**2/(b+e))-((a*p+e*w)**2+b*e*w**2)/(b+e))
ok('Lean constant, theta>=0',cert(a**2/b)-((a*p+e*w/2)**2/b+e*(1-e/(4*b))*w**2))
ok('Lean constant, theta<=0',cert(a**2/e)-((a*p+(2*e-b)*w/2)**2+b*(4*e-b)/4*w**2)/e)
W=(q+1)/s*x**2+y**2+(z-2*(q+1))**2; r=q+1
ok('bounded',D(W)-(-2*r*x**2-2*y**2-b*(z-2*r)**2-b*z**2+4*b*r**2))
# extension
G=-(x**2+s*y**2+s*z**2-2*q*s*z)/(2*s)
ok('E1',(y-x)**2-b*(q*w-w**2)-D(G))
C=2*b*(b+1-s)/(b+2)
ok('E2 linear improvement',goal-C*q*w-b/((b+2)*(2*s-b))*p**2-D(q*A+R-b/(b+2)*R+b/((b+2)*(2*s-b))*p**2/(4*s)))
d=b-2*s
ok('E3 Lyapunov',(s+1)*(y-x)**2+(x**2-b*z)**2/d-D((s+1)*G+R-p**2/(4*s*d)))
ok('E3 b=2s',((s+1)*(y-x)**2+w*p-D((s+1)*G+R)).subs(b,2*s))
Y2=y**2-b*q-b*((q-1)*w-w**2); ok('y^2',Y2-D(-(y**2+z**2)/2+r*z))
A4=(2*s**2+2*s+b*s-b); B4=s*(2*s+b+2)
X4=x**4-b**2*q**2-b*(A4*q*w-B4*w**2)
mon=[x**4,x**2*z,x**2,x*y,y**2,z**2,z]; c=symbols('c0:7'); V=sum(u*m for u,m in zip(c,mon))
S=solve(Poly(together(expand(D(V)-X4)).as_numer_denom()[0],x,y,z).coeffs(),c,dict=True); V=V.subs(S[0]).subs({u:0 for u in c}); ok('x^4',X4-D(V)); print('  V_x4 =',factor(V))
ok('x^4 threshold',A4*(b+2)-b*(s+1)*(2*s+b+2)-(4*s*(s+1)-2*b*(b+2)))
l=symbols('l'); X=symbols('X'); J=Matrix(f).jacobian([x,y,z]).subs({x:X,y:X,z:q})
P=Poly(expand((l*eye(3)-J).det()).subs(X**2,b*q),l).all_coeffs(); print('char poly',[factor(u) for u in P]); ok('RH',P[1]*P[2]-P[3]-b*((q+1)*(b+1-s)+s*(s+b+3)))
assert not z0(cert(a**2/(b+e))-((a*p+e*w)**2+2*b*e*w**2)/(b+e)); print('altered certificate rejected')
