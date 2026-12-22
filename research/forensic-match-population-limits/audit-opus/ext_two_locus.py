"""EXTENSION: haplotypes, L=2, every 0<u<1 and every N>=1: P_M/P_U < 2, and P_M/P_U strictly increasing in N.
Exact: all coefficients in s=q^-2-1>0, x=2N-2>=0 are positive, and a pure-s term exists so x=0 is covered."""
import sympy as sp
from contextlib import redirect_stdout
import io
with redirect_stdout(io.StringIO()):
    import figs10_11 as g
from engine import hap,system,solve
F,D,q=g.F,g.D,g.q
s,x=sp.symbols('s x')
def shifted(p):
    P=sp.Poly(sp.expand(p.subs(D,2+x)),q,x); lo=min(m[0] for m in P.monoms()); hi=P.degree(q)
    assert all((m[0]-lo)%2==0 for m in P.monoms())
    return sp.Poly(sp.expand(sum(c*(1+s)**((hi-m[0])//2)*x**m[1] for m,c in P.terms())),s,x)   # = p*q^-hi, positive multiple
for name,e in (('2-F',2-F),('dF/dD',sp.diff(F,D)),('1-F at D=2',1-F.subs(D,2)),('F-1 at D=4',F.subs(D,4)-1)):
    n,d=sp.fraction(sp.cancel(sp.together(e)))
    n,d=shifted(n),shifted(d)
    sg=1 if d.coeffs()[0]>0 else -1
    ok=all(sg*c>0 for c in n.coeffs()) and all(sg*c>0 for c in d.coeffs())
    pure=[m for m in n.monoms() if m[1]==0]; pd=[m for m in d.monoms() if m[1]==0]
    print(name,'all signs positive:',ok,'pure-s terms num/den:',len(pure),len(pd)); assert ok and pure and pd
# independent numeric cross-check against engine.py
import random
random.seed(1)
for _ in range(30):
    N=random.choice([1,2,3,7,50,10**4]); u=random.random()
    P={m:solve(system(hap(2),m,2*N,1.0),1-u)[next(iter(hap(2)))] for m in 'UM'}
    assert abs(P['M']/P['U']/float(F.subs({D:2*N,q:sp.Float(1-u,30)}))-1)<1e-8
print('engine agreement ok; F(N->oo)=',sp.simplify(sp.limit(F,D,sp.oo)))
