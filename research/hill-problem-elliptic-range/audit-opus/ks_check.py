"""Independent symbolic check: Hamilton equations of the KS Hamiltonian K
versus the proof's equation (3), modulo the phase vector field."""
import sympy as sp
a1,a2,b1,b2,v1,v2,c1,c2,G,mu=sp.symbols('a1 a2 b1 b2 v1 v2 c1 c2 Gamma mu',real=True)
a=a1+sp.I*a2; b=b1+sp.I*b2; v=v1+sp.I*v2; c=c1+sp.I*c2
r=a1**2+a2**2+b1**2+b2**2
x=sp.re(sp.expand(2*sp.conjugate(a)*b))
ell=sp.im(sp.expand(sp.conjugate(b)*c-sp.conjugate(a)*v))
K=sp.Rational(1,2)*(v1**2+v2**2+c1**2+c2**2)-1+G*r/2+r*(r**2-3*x**2)/2-r*ell
qs=[a1,a2,b1,b2]; ps=[v1,v2,c1,c2]
dq=[sp.diff(K,p) for p in ps]; dp=[-sp.diff(K,q) for q in qs]
XK=dq+dp  # order a1,a2,b1,b2,v1,v2,c1,c2
D0=G+3*r**2-3*x**2-2*ell
ap=v; bp=c-2*sp.I*r*b; vp=-D0*a+6*r*x*b; cp=-D0*b+6*r*x*a-2*sp.I*r*c
X3=[sp.re(ap),sp.im(ap),sp.re(bp),sp.im(bp),sp.re(vp),sp.im(vp),sp.re(cp),sp.im(cp)]
# phase generator i*(a,b,v,c)
ph=[-a2,a1,-b2,b1,-v2,v1,-c2,c1]
J0=sp.im(sp.expand(sp.conjugate(a)*v+sp.conjugate(b)*c))
for s in (1,-1):
    diff=[sp.simplify(sp.expand(X3[i]-XK[i]-s*r*ph[i])) for i in range(8)]
    print('sign',s,'residuals:',diff)
print('J0=',sp.expand(J0))
