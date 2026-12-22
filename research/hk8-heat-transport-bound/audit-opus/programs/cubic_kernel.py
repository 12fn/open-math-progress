#!/usr/bin/env python3
"""Which quadratic V (all 36 quadratic coefficients, no symmetry) have zero cubic part of f.grad V?  sigma, R do not enter."""
from sympy import *
k=symbols('k',positive=True); X=symbols('p11 p01 p12 t11 t02 t12 p03 t04'); a,b,e,T,Z,W,c,O=X
def run(k):
    x=k**2;A=x+1;B=x+4
    N=[k/2*(x+3)/A*b*e-3*k/2*(x-5)/A*e*c,-3*k/4*a*e,-k**3/(2*B)*a*b+3*k/2*(x-8)/B*a*c,-k*a*Z-k/2*b*W+3*k/2*W*c,k/2*a*T,k/2*b*T-3*k/2*c*T+2*k*e*O,k/4*a*e,-k*e*W]
    mons=[X[i]*X[j] for i in range(8) for j in range(i,8)]; cs=symbols('v0:36')
    V=sum(q*mm for q,mm in zip(cs,mons)); eq=Poly(expand(sum(N[i]*diff(V,X[i]) for i in range(8))),*X).coeffs()
    sol=solve(eq,cs,dict=True)[0]; free=[q for q in cs if q not in sol]
    zero=[str(mm) for q,mm in zip(cs,mons) if simplify(sol.get(q,q))==0]
    return len(free),[str(mm) for q,mm in zip(cs,mons) if str(mm) not in zero],{str(mons[cs.index(q)]):factor(v) for q,v in sol.items() if v!=0}
print(run(k))
for v in (sqrt(5),2*sqrt(2),Integer(1)): print(v,run(v)[:2])
