"""Figs. 10 and 11 transcribed by hand (r general), solved symbolically; u->1 limit; and the L=2 haplotype inequality for all u, N."""
import sympy as sp
from engine import hap,system,ecount
D,q,r=sp.symbols('D q r',positive=True)
f=lambda n,k: sp.ff(D,k)/D**n
g1,g2,g3=sp.symbols('g1 g2 g3')
e=q**2/(D-q**2*(D-1))           # Fig. 9
O1=f(4,4)*g1+f(4,3)*(4*g2+2*e)+f(4,2)*(2*g3+4*e+1)+f(4,1)
O2=f(3,3)*g2+f(3,2)*(g3+2*e)+f(3,1)
U=[g1-q**4*O1, g2-q**4*(r*O1+(1-r)*O2), g3-q**4*(r**2*O1+2*r*(1-r)*O2+(1-r)**2*(f(2,2)*g3+f(2,1)))]
M=[g1-q**4*O1,
   g2-q**4*(r/D**2*((D-2)*(D-3)*g1+(D-2)*(3*g2+2*e)+g3+2*e+1)+(1-r)*O2),
   g3-q**4*(r**2/D*((D-2)*g1+g3+1)+2*r*(1-r)/D*((D-2)*g2+2*e)+(1-r)**2*(f(2,2)*g3+f(2,1)))]
h=sp.Rational(1,2)
sol={}
for n,E in (('U',U),('M',M)):
    assert all(sp.simplify(x.subs({q:1,g1:1,g2:1,g3:1}))==0 for x in E)   # consistency test the paper recommends
    sol[n]=sp.factor(sp.solve([x.subs(r,h) for x in E],[g1,g2,g3],dict=True)[0][g3])
    print(n,'leading coefficient',sp.factor(sp.cancel(sol[n]/q**4).subs(q,0)))
F=sp.cancel(sol['M']/sol['U'])
print('limit u->1:',sp.factor(F.subs(q,0)), '  limit u->0:',sp.factor(F.subs(q,1)),'  D->oo:',sp.limit(F,D,sp.oo))
for u in ('1/10','1/100','1/1000'): print(u,sp.N(F.subs({D:20000,q:1-sp.Rational(u)}),8))
# general r limit
print('general r limit:',sp.factor(((r**2+(1-r)**2)/D)/(r**2/D**2+2*r*(1-r)/D**2+(1-r)**2/D)))
s=sp.symbols('s',nonnegative=True); x=sp.symbols('x',nonnegative=True)
for name,expr in (('2-F',2-F),('F-1',F-1),('limit-F',F.subs(q,0)-F),('-dF/dq',-sp.diff(F,q)),('dF/dD',sp.diff(F,D))):
    n,d=sp.fraction(sp.together(sp.cancel(expr)))
    res=[]
    for p in (n,d):
        # Q=q^2 in (0,1): q^2=1/(1+s); D=2+x
        P=sp.Poly(sp.expand(p.subs(D,2+x)),q,x)
        deg=P.degree(q); odd=[m[0]%2 for m in P.monoms()]
        k=min(m[0] for m in P.monoms()); t=(deg-k)
        assert all((m[0]-k)%2==0 for m in P.monoms())
        Z=sp.Poly(sp.expand(sum(c*(1+s)**((deg-m[0])//2)*x**m[1] for m,c in P.terms())),s,x)
        cs=Z.coeffs(); res.append(('+' if all(c>0 for c in cs) else '-' if all(c<0 for c in cs) else 'mixed',len(cs)))
    print(name,'numerator/denominator coefficient signs in (s,x):',res)
print('F =',sp.factor(F))
