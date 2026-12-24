"""Exact algebra (SymPy): the identity (4) behind the common bracket, the square with beta = 1, and the worked example of the README."""
import sympy as sp

# 1. Identity (4): w_tt + w_thth - b^2 w = 4 b^2 cos(th) g^(-b-1) for w = g^(-b), g = 2 cosh t - 2 cos th.
# Every term is g^(-b-2) times a polynomial in C = cosh t and z = cos th.
b, C, z = sp.symbols("b C z")
g = 2 * C - 2 * z
w_tt = b * (b + 1) * 4 * (C**2 - 1) - 2 * b * C * g          # each line is divided by g^(-b-2)
w_thth = b * (b + 1) * 4 * (1 - z**2) - 2 * b * z * g
assert sp.expand(w_tt + w_thth - b**2 * g**2 - 4 * b**2 * z * g) == 0
# the two second derivatives themselves, for a symbolic exponent
t, th = sp.symbols("t th", real=True)
G = 2 * sp.cosh(t) - 2 * sp.cos(th)
for var, poly in ((t, w_tt), (th, w_thth)):
    d = sp.simplify(sp.diff(G ** (-b), var, 2) / G ** (-b)) * G**2
    assert sp.simplify(d - poly.subs({C: sp.cosh(t), z: sp.cos(th)})) == 0
print("identity (4): exact, for every exponent")

# 2. The square with beta = 1 on a side ray, R = r^2.
R = sp.symbols("R", positive=True)
r = sp.sqrt(R)
zs = [1 / sp.sqrt(2), 1 / sp.sqrt(2), -1 / sp.sqrt(2), -1 / sp.sqrt(2)]
D = [1 + R - 2 * r * x for x in zs]
Q = sp.simplify(r**3 * sum((x - r) / d**2 for x, d in zip(zs, D)))
E = sp.simplify(sum((1 - r * x) / d**2 for x, d in zip(zs, D)))
Q0 = 4 * R**2 * (1 - 2 * R - R**2) / (1 + R**2) ** 2
E0 = 4 * (1 + 2 * R - R**2) / (1 + R**2) ** 2
assert sp.simplify(Q - Q0) == 0 and sp.simplify(E - E0) == 0
assert sp.simplify(Q0.subs(R, 1 / R) + E0) == 0
assert sp.simplify(sp.diff(Q0, R) - 8 * R * (1 + R) * (1 - 4 * R + R**2) / (1 + R**2) ** 3) == 0
assert sp.simplify(sp.diff(E0, R) - 8 * (1 + R) * (1 - 4 * R + R**2) / (1 + R**2) ** 3) == 0
Rc = 2 - sp.sqrt(3)
assert sp.expand(1 - 4 * Rc + Rc**2) == 0
assert sp.expand(((sp.sqrt(6) - sp.sqrt(2)) / 2) ** 2 - Rc) == 0
qp, qm = (3 * sp.sqrt(3) - 5) / 2, (3 * sp.sqrt(3) + 5) / 2
assert sp.simplify(Q0.subs(R, Rc) - qp) == 0 and sp.simplify(E0.subs(R, Rc) - qm) == 0
print("square, beta = 1: r_c^2 = 2 - sqrt 3, q+ = (3 sqrt 3 - 5)/2 = %.6f, q- = (3 sqrt 3 + 5)/2 = %.6f" % (qp, qm))

# 3. The worked example: q = 2/25 at r^2 = 1/3 and q = -126/25 at r^2 = 3, in Cartesian coordinates.
X, Y = sp.symbols("X Y", real=True)
corners = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def potential(q):
    return sum(1 / ((X - a) ** 2 + (Y - c) ** 2) for a, c in corners) + q / (X**2 + Y**2)


for q, x in ((sp.Rational(2, 25), 1 / sp.sqrt(6)), (-sp.Rational(126, 25), sp.sqrt(6) / 2)):
    V = potential(q)
    at = {X: x, Y: x}
    grad = [sp.radsimp(sp.diff(V, v).subs(at)) for v in (X, Y)]
    assert [sp.simplify(e) for e in grad] == [0, 0]
    a, c = (sp.radsimp(sp.diff(V, X, 2).subs(at)), sp.radsimp(sp.diff(V, X, Y).subs(at)))
    assert float(a + c) * float(a - c) < 0       # second derivatives along and across the ray: a saddle
    print("q = %s: the gradient is exactly 0 at (x, x) with x = %s = %.6f, a saddle" % (q, x, x))
poly = sp.Poly(sp.numer(sp.together(Q0 - sp.Rational(2, 25))), R)
roots = [float(s) for s in poly.nroots(n=20) if abs(sp.im(s)) < 1e-15 and sp.re(s) > 0]
assert len(roots) == 2
print("q = 2/25: the side ray has equilibria at r = %.4f and r = %.4f" % tuple(sorted(s**0.5 for s in roots)))

# 4. Logarithmic potential: n w^n + q (w^n - 1) = 0, so w^n = q/(n+q).
n, q, u = sp.symbols("n q u")
assert sp.solve(n * u + q * (u - 1), u) == [q / (n + q)]
print("exact.py: all assertions hold")
