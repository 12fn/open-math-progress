"""Row 5 of the FALSE table over Q(rates): the Theorem 1 test with d=(1,1,1) instead of a solution of (dA)_v=0, and with a right d."""
import sympy as sp
from sympy.polys.matrices import DomainMatrix
E=[(0,1),(0,2),(1,0)]; a=sp.symbols('a0:3'); q=sp.symbols('q0:3'); s=sp.Symbol('s'); A=sp.zeros(3)
for x,(j,i) in zip(a,E): A[i,j]=x
for v in range(3): A[v,v]=q[v]
M=s*sp.eye(3)-A; m=M.copy(); m.row_del(1); m.col_del(2)
c=sp.Poly(M.det(),s).all_coeffs()+sp.Poly(m.det(),s).all_coeffs(); var=list(a)+list(q); ed=E+[(v,v) for v in range(3)]
J=[[sp.diff(sp.expand(f),x) for x in var] for f in c]; r=lambda R:DomainMatrix.from_Matrix(sp.Matrix(R)).to_field().rank()
def test(d): return r(J+[[d[i] if j==v else 0 for j,i in ed] for v in (0,1)])-r(J)
print('rank J =',r(J),' d=(1,1,1): rank gained',test([1,1,1]),'of 2 (2 = "kept")')
t=sp.symbols('t0:3'); sol=sp.solve([sum(t[i]*A[i,v] for i in range(3)) for v in (0,1)],t[:2],dict=True)[0]; d=[sp.simplify(sol.get(x,x).subs(t[2],1)) for x in t]
print('d =',d,': rank gained',test(d),'of 2')
