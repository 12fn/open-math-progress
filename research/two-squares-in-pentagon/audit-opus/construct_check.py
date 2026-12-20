# Exact check of the claimed construction, pentagon built independently from angles.
import sympy as sp
c72, s72 = sp.cos(2*sp.pi/5), sp.sin(2*sp.pi/5)
# side-1 regular pentagon, base from (-1/2,0) to (1/2,0), counterclockwise
V = [sp.Matrix([-sp.Rational(1,2),0]), sp.Matrix([sp.Rational(1,2),0])]
ang = 0
for k in range(3):
    ang += 2*sp.pi/5
    V.append(V[-1] + sp.Matrix([sp.cos(ang), sp.sin(ang)]))
V = [sp.Matrix([sp.nsimplify(sp.simplify(v[0])), sp.simplify(v[1])]) for v in V]
closure = sp.simplify((V[4] + sp.Matrix([sp.cos(8*sp.pi/5), sp.sin(8*sp.pi/5)]) - V[0]).norm())
print("pentagon closes:", closure)
print("vertices:", [tuple(sp.N(x,20) for x in v) for v in V])
r = sp.sqrt(5-2*sp.sqrt(5))
M = (5+r**2)/(2*r*(2+r))
s = M-1
A = [(-sp.Rational(1,2),0),(sp.Rational(1,2),0),(sp.Rational(1,2),1),(-sp.Rational(1,2),1)]
B = [(-s/2,1),(s/2,1),(s/2,1+s),(-s/2,1+s)]
def cross(i, q):
    a, b = V[i], V[(i+1)%5]
    return sp.simplify((b[0]-a[0])*(q[1]-a[1]) - (b[1]-a[1])*(q[0]-a[0]))  # >=0 inside (ccw)
ok = True
for name, sq in (("A",A),("B",B)):
    for q in sq:
        for i in range(5):
            val = cross(i, q)
            vn = sp.N(val, 50)
            tight = sp.simplify(sp.radsimp(val)) == 0 or abs(vn) < sp.Float('1e-45')
            if tight:
                # exact zero check via minimal polynomial
                z = sp.minimal_polynomial(sp.nsimplify(val) if False else val, sp.Symbol('x'))
                print(f"{name} corner {tuple(sp.N(c,12) for c in q)} on edge {i}: min poly {z}")
            elif vn < 0:
                ok = False; print("OUTSIDE", name, q, i, vn)
print("containment ok:", ok)
print("interiors disjoint: A has y<=1, B has y>=1 (horizontal separator y=1)")
print("s =", sp.N(s, 30), " 0<s<1:", 0 < sp.N(s) < 1)
print("sum =", sp.N(1+s, 40))
print("closed form M =", sp.N(M, 40))
# independent check: B top corners touch roof -> solve directly from geometry
x = sp.Symbol('x', positive=True)
apex = V[3]; rv = V[2]
# roof line through V2,V3; corner (x/2, 1+x)
sol = sp.solve(sp.Eq((apex[0]-rv[0])*(1+x-rv[1]) - (apex[1]-rv[1])*(x/2-rv[0]), 0), x)
print("independent s from roof contact:", [sp.N(t,30) for t in sol])
print("matches M-1:", [sp.simplify(sp.nsimplify(t) - s) for t in sol], abs(sp.N(sol[0]-s,60)))
