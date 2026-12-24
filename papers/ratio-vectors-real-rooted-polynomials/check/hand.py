"""The pair of sextics with the ratios 1/3, 20/39, 1/2, 19/39, 2/3 (Theorem 2): exact algebra, then a direct computation."""
import sympy as sp
from mpmath import mp
from ratios import ratios, turning_points

u = sp.symbols("u")
v = u**2 + 73
z = [v, v + 234, v + 18 * u + 234]               # the positive zeros, multiplied by v
x = [v + 114, v + 12 * u + 234]                  # the claimed positive turning points, multiplied by v
f = u**4 - 111 * u**3 + 2777 * u**2 - 7410 * u + 758290
A, B, C = [q**2 for q in z]
assert sp.expand(3 * (x[0]**2 + x[1]**2) - 2 * (A + B + C)) == 0
print("3(X1^2 + X2^2) - 2(A + B + C) = 0 for all u")
assert sp.expand(3 * x[0]**2 * x[1]**2 - (A * B + A * C + B * C) + 432 * u * f) == 0
print("3 X1^2 X2^2 - (AB + AC + BC) = -432 u f(u) for all u")
assert sp.expand((u - 234) * v**2 + 3 * (41 * u**2 + 877 * u - 3432) * v + 9 * (3119 * u**2 + 62322 * u + 222066) - u * f) == 0
print("the intermediate form in the paper: correct")
assert sp.simplify((x[0] - z[0]) / (z[1] - z[0]) - sp.Rational(19, 39)) == 0
assert sp.simplify((x[1] - z[1]) / (z[2] - z[1]) - sp.Rational(2, 3)) == 0
print("ratios 114/234 = 19/39 and 12u/(18u) = 2/3")
values = [int(f.subs(u, k)) for k in (45, 46, 71, 72)]
print("f at 45, 46, 71, 72:", values)
assert values == [34015, -33278, -85403, 64066]
assert sp.Poly(f, u).count_roots() == 2
print("number of real zeros of f: 2")

mp.dps = 30
for lo, hi in ((45, 46), (71, 72)):
    U = mp.findroot(lambda t: t**4 - 111 * t**3 + 2777 * t**2 - 7410 * t + 758290, (lo, hi), solver="anderson")
    V = U**2 + 73
    b, c = 1 + 234 / V, 1 + (18 * U + 234) / V
    r = [-c, -b, mp.mpf(-1), mp.mpf(1), b, c]
    s = ratios(r, [1] * 6)
    print("\nu =", mp.nstr(U, 15), "  b =", mp.nstr(b, 12), "  c =", mp.nstr(c, 12))
    print("  positive turning points:", *[mp.nstr(q, 12) for q in turning_points(r, [1] * 6)[3:]])
    print("  ratios by bisection:    ", *[mp.nstr(q, 12) for q in s])
    assert all(abs(p - mp.mpf(q[0]) / q[1]) < 1e-25 for p, q in zip(s, ((1, 3), (20, 39), (1, 2), (19, 39), (2, 3))))
    h, k = 13 / U, V / (9 * U)
    t = ratios([mp.mpf(-1), mp.mpf(0), h, h + k, 2 * h + k, 2 * h + k + 1], [1] * 6)
    assert max(abs(p - q) for p, q in zip(s, t)) < 1e-25
    print("  normal form with the gaps 1, h, k, h, 1: h = 13/u =", mp.nstr(h, 12), " k = (u^2+73)/(9u) =", mp.nstr(k, 12), " same ratios")
