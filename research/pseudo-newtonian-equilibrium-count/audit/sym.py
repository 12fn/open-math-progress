# symbolic checks of every displayed identity, derived from the raw potential
from sympy import *
m,q,u,t,z,x,y,A,X,Y,v,r=symbols('m q u t z x y A X Y v r',positive=True)
a=1-m
def ok(n,e): print(n, 'OK' if simplify(e)==0 else 'FAIL')
xx,yy=symbols('xx yy',real=True)
def V(x,y):
    s=(x**2+y**2)/2
    for M,P in((a,-m),(m,a)):
        R=sqrt((x-P)**2+y**2); s+=M/R-(2*q/3)*M**3/(2*R**3)
    return s
gx,gy=diff(V(xx,yy),xx),diff(V(xx,yy),yy)
def w(M,P):
    R=sqrt((xx-P)**2+yy**2); return M/R**3*(1-q*M**2/R**2)
ok('gx',gx-(xx-w(a,-m)*(xx+m)-w(m,a)*(xx-a))); ok('gy',gy-yy*(1-w(a,-m)-w(m,a)))
# axial raw forces, |x-X| signs by hand
def f(sa,sm,X0):  # sa = sign(x+m), sm = sign(x-a)
    ra=sa*(X0+m); rm=sm*(X0-a)
    return X0-a*sa/ra**2+q*a**3*sa/ra**4-m*sm/rm**2+q*m**3*sm/rm**4
d=symbols('d',positive=True)
Fd=lambda d:u+(1-d)*(1-(1+u)**-2)-d/u**2+q*(d**3/u**4+(1-d)**3/(1+u)**4)
ok('right',f(1,1,a+u)-Fd(m)); ok('left',-f(-1,-1,-m-u)-Fd(a))
P=Poly(expand(cancel(u**4*(1+u)**4*Fd(d))),u); print('P coeffs asc',[factor(c) for c in P.all_coeffs()[::-1]])
s=1-t; Fi=t-m-a/t**2+m/s**2+q*(a**3/t**4-m**3/s**4); ok('interior',f(1,-1,t-m)-Fi)
Pi=Poly(expand(cancel(Fi.subs(t,z/(1+z))*z**4*(1+z))),z); print('Pi coeffs asc',[factor(c) for c in Pi.all_coeffs()[::-1]])
for i,c in enumerate([10*q*a**3-a,10*q*a**3-3*a,q*(5*a**3-m**3)-3*a,3*m+q*(a**3-5*m**3),3*m-10*q*m**3,m-10*q*m**3]): ok('block%d'%(i+2),Pi.all_coeffs()[::-1][i+2]-c)
h=lambda r:r**2*(1-r**3)
ok('h refl',h(1-r)-h(r)-r*(1-r)*(1-2*r)*(3-r+r**2))
p=1+t
raw=(s**-2+p**-2-2)*(A**3/t**4+p**-4)-(s**-4+p**-4)*(A/t**2-t*(1+A)-1+p**-2)
G=(3-t**2)*s**2*(p**4*A**3+t**4)-(1+6*t**2+t**4)*((A-t**3*(1+A)-t**2)*p**2+t**2)
print('G ratio',factor(simplify(raw*s**4*p**6*t**2/G)))
# and raw really is sign of E_a-J
mm=1/(1+A); aa=A/(1+A)
J=(aa/t**2-mm/s**2+mm-t)/(aa**3/t**4-mm**3/s**4); Ea=(aa/t**2-t-mm*(1-p**-2))/(aa**3/t**4+mm**3/p**4)
print('E_a-J over G',factor(simplify((Ea-J)/G)))
for j in(0,1):
    g=Poly(expand(cancel((2+X)**9*G.subs({t:(1+j*X)/(2+X),A:(1+j*X)**2+Y},simultaneous=True))),X,Y)
    cs=g.coeffs(); print('G sub',j,'min coef',min(cs),'n',len(cs),'X0Y0',g.coeff_monomial(1),'X0Y1',g.coeff_monomial(Y),'deg',g.degree(X),g.degree(Y))
