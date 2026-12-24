"""Checks for README.md and PROOF.md. Standard Python only (3.9 or later), about ten seconds.
Run: python3 check.py
Sections 1, 3 and 4 use exact fractions. Sections 2, 5 and 6 use 60 decimal digits; they are tests and not proofs."""
import itertools, math, random
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 60
EPS = D(10) ** -45


def ok(name, value):
    print(f"  {name}: {'ok' if value else 'WRONG'}")
    assert value, name


# ---------------------------------------------------------------- the solver: the map T of PROOF.md, Section 4, repeated
def solve(P):
    """P = squares of the p_j as Decimals. Returns x_1 > ... > x_n and the roots u_0, ..., u_(n-1)."""
    n = len(P)
    x = [D(1)]
    for q in P:
        x.append(x[-1] / q)
    for _ in range(500):
        u = []
        for i in range(n):                  # the root u_i = x_i (1 +- e): solve e * R(e) = 1 with Newton steps
            side = 1 if (n - i) % 2 else -1             # above x_i if n - i is odd, below it otherwise
            others = [x[i] / v for k, v in enumerate(x) if k != i]
            e = 0
            for _ in range(80):
                r, slope = D(1), D(0)                   # R = product of |z/x_k - 1| over k != i
                for q in others:
                    r *= abs((1 + side * e) * q - 1)
                    slope += side * q / ((1 + side * e) * q - 1)
                new_e = 1 / r if e == 0 else e - (e - 1 / r) / (1 + e * slope)
                done = abs(new_e - e) < D(10) ** -57
                e = new_e
                if done:
                    break
            z = x[i] * (1 + side * e)
            assert x[i] / 2 < z < 2 * x[i]
            u.append(z)
        new = [D(1)] + [u[j] / P[j] for j in range(n)]
        d = max(abs(a / b - 1) for a, b in zip(new, x))
        x = new
        if d < D(10) ** -50:
            return x[1:], u
    raise ArithmeticError("no convergence")


def equations(P, x):
    """largest error of the equations (1) of PROOF.md: sum (P_j^k - 1) x_j^k = 1 for k = 1, ..., n"""
    return max(abs(sum((P[j] ** k - 1) * x[j] ** k for j in range(len(P))) - 1) for k in range(1, len(P) + 1))


def distance(p, x):
    """p_1 ... p_n times the sum of (p_j - 1) |a_j - 1/(p_1 ... p_j)|"""
    q, s = D(1), D(0)
    for pj, xj in zip(p, x):
        q *= pj
        s += (pj - 1) * abs(xj.sqrt() - 1 / q)
    return s * q


def full_check(p):
    """solve for one tuple p, test the equations and the bounds of PROOF.md, Sections 3 to 6, return the distance"""
    p = [D(v) for v in p]
    P = [v * v for v in p]
    n = len(p)
    x, u = solve(P)
    assert equations(P, x) < EPS
    X = [D(1)] + x
    for j in range(1, n + 1):
        t = X[j] / X[j - 1]
        assert t < (D("0.25") if (n - j) % 2 else D("0.42"))
        w = u[j - 1] / X[j - 1]
        assert (D("0.94") < w < 1) if (n - j) % 2 else (1 < w < D("1.68"))
        assert j > n - 2 or abs(w - 1) < D(1) / 217
        assert j == n or t < D("0.252")                                             # (5)
        V = math.prod((1 - u[j - 1] / X[k] for k in range(j - 1)), start=D(1))      # V_(j-1) in (4)
        assert V > (D(1) / 3 if j == n else D("0.68"))
    assert (u[-1] / X[n - 1] - 1) * (P[-1] - 1) < D("2.02")                         # (6)
    size, S = math.prod(p), sum(X[n] / v for v in X)
    assert S < D("1.5625") and abs(size * size * X[n] / S - 1) < EPS                # (7)
    a = [v.sqrt() for v in X]
    parts = [size * abs(p[j] * a[j + 1] - a[j]) for j in range(n)]                  # the parts of (8)
    parts[-1] *= 1 - 1 / p[-1]
    assert parts[-1] < D("0.3149") and sum(parts[-2:-1]) < D("0.1162") and sum(parts[:-2]) < D("0.0092")
    d = distance(p, x)
    assert d < D("0.45") and d < sum(parts) + EPS                                   # (8)
    return d, x


def moments(p, x):
    """largest error of the even moments 2, ..., 2n of Z, from the list of all values of Z; and the ruler property:
    the k-th value in dictionary order is closer than 0.45/N to the centre of the k-th of N equal parts"""
    a = [v.sqrt() for v in x]
    values = [D(0)]
    for pj, aj in zip(p, a):
        values = [v + aj * k for v in values for k in range(pj - 1, -pj, -2)]
    size = len(values)                                          # the list is in dictionary order, largest first
    ruler = all(abs(v - (1 - D(2 * k + 1) / size)) * size < D("0.45") for k, v in enumerate(values))
    err = max(abs(sum(v ** (2 * k) for v in values) / size - D(1) / (2 * k + 1)) for k in range(1, len(p) + 1))
    return err, ruler


print("1. The example p = (2, 3), exactly, with numbers u + v*sqrt(30)")


class R:
    def __init__(s, u, v=0): s.u, s.v = F(u), F(v)
    def __add__(s, o): return R(s.u + o.u, s.v + o.v)
    def __mul__(s, o): return R(s.u * o.u + 30 * s.v * o.v, s.u * o.v + s.v * o.u)
    def __eq__(s, o): return (s.u, s.v) == (o.u, o.v)


for sign in (1, -1):
    x1, x2 = R(F(15, 105), F(2 * sign, 105)), R(F(10, 140), F(-sign, 140))
    ok(f"sign {sign:+d}: 3 x1 + 8 x2 = 1 and 15 x1^2 + 80 x2^2 = 1",
       R(3) * x1 + R(8) * x2 == R(1) and R(15) * x1 * x1 + R(80) * x2 * x2 == R(1))
    a = [(D(z.u.numerator) / z.u.denominator + D(z.v.numerator) / z.v.denominator * D(30).sqrt()).sqrt() for z in (x1, x2)]
    print(f"     a = {a[0]:.6f} (two points), {a[1]:.6f} (three points)")
    second, fourth = (sum((s * a[0] + t * a[1]) ** k for s in (1, -1) for t in (2, 0, -2)) / 6 for k in (2, 4))
    ok("the six values of Z have the second moment 1/3 and the fourth 1/5",
       abs(second - D(1) / 3) < EPS and abs(fourth - D(1) / 5) < EPS)

print("2. Solutions for many p (60 digits)")
print("   p                    a_1, ..., a_n                                         distance times p_1...p_n")
for p in ((2,), (2, 2), (2, 3), (3, 2), (2, 3, 4), (4, 3, 2), (2, 50, 2), (2, 2, 2, 2), (2,) * 6, (2,) * 9):
    d, x = full_check(p)
    a = ", ".join(f"{v.sqrt():.6f}" for v in x[:5]) + (", ..." if len(x) > 5 else "")
    print(f"   {str(p) if len(p) < 7 else '(2, ..., 2), n = ' + str(len(p)):20s} {a:53s} {d:.6f}")
best = {}
for n in range(1, 5):
    for p in itertools.product((2, 3, 4, 7, 50), repeat=n):
        d, x = full_check(p)
        best[n] = max(best.get(n, (D(0), 0)), (d, p))
        if math.prod(p) <= 400:
            err, good = moments(p, x)
            assert err < EPS and good
print("   all p with entries 2, 3, 4, 7, 50; largest distance for n = 1, 2, 3, 4:",
      ", ".join(f"{best[n][0]:.6f} at {best[n][1]}" for n in best))
ok("equations, order, all bounds of PROOF.md; for p_1...p_n <= 400 also the moments and one value in each part of the ruler", True)
found = set()
for perm in itertools.permutations(range(3)):
    x = full_check([(2, 3, 4)[i] for i in perm])[1]
    y = [None] * 3
    for i, v in zip(perm, x):
        y[i] = round(v, 30)
    found.add(tuple(y))
ok("p = (2, 3, 4) in all orders gives 6 different solutions of one system", len(found) == 6)
random.seed(1)
top = D(0)
for _ in range(150):
    p = [2 + D(random.expovariate(random.choice((.3, 3, 30)))) for _ in range(random.randint(1, 6))]
    top = max(top, full_check(p)[0])
print(f"   150 random tuples of real p_j >= 2: all bounds hold, largest distance {top:.4f}")

print("3. The box lemma (exact fractions)")
prod = F(1)
for k in range(12):
    prod *= (1 - F(1, 2 ** (3 * k + 1))) * (1 - F(1, 2 ** (3 * k + 2)))
low = prod * (1 - F(1, 2 ** 35))              # the remaining factors: 1 minus the sum of the remaining terms
print(f"   product of (1 - 1/2)(1 - 1/4)(1 - 1/16)(1 - 1/32)... > {float(low):.6f}")
ok("three times the product is above 1", 3 * low > 1)


def H(z, x):
    r = F(1)
    for v in x:
        r *= abs(z / v - 1)
    return r


count, small = 0, F(100)
for n in range(1, 9):
    limit = [None] + [F(1, 4) if (n - j) % 2 else F(1, 2) for j in range(1, n + 1)]
    for trial in range(60):
        x = [F(1)]
        for j in range(1, n + 1):
            x.append(x[-1] * limit[j] * (1 if trial == 0 or random.random() < .5 else F(random.randint(1, 50), 50)))
        for i in range(n):
            if (n - i) % 2:
                for z in ((2 * x[i],) if i == 0 else (2 * x[i], x[i - 1] / 2)):
                    small, count = min(small, H(z, x)), count + 1
ok(f"H > 1 at {count} test points in the box and at its corners, smallest value {float(small):.4f}", small > 1)

print("4. The constants of the last section (exact fractions, square roots rounded up)")


def up(q):
    """a fraction slightly above the square root of q"""
    m = 10 ** 12
    return F(math.isqrt(math.floor(q * m * m)) + 1, m)


def product(w, terms=30):
    al, r = F(252, 1000), F(1)
    for m in range(1, terms):
        r *= 1 - w * al ** m
    return r * (1 - 2 * w * al ** terms)


al, tn, w = F(252, 1000), F(42, 100), F(168, 100)
ok("218/217/4 < 0.252", F(218, 217) / 4 < al)
ok("h(1.68) > 1 and h(2) > 1", 3 * (w - 1) * product(w) > 1 and 3 * product(F(2)) > 1)
ok("product with 1.68 is above 1/2.02", product(w) > 1 / F(202, 100))
ok("product with 218/217 is above 0.68", product(F(218, 217)) > F(68, 100))
S = up(1 + tn / (1 - al))
ok("sqrt(S) < 1.25", S < F(125, 100))
c = F(202, 100)
one = F(125, 100) * c / (4 + 2 * (up(2 * c) - F(1, 10 ** 11)))
eps = 1 / (3 * (4 / tn - 1) * F(68, 100))
ok("w + sqrt(w) > 1.91 for j = n - 1", 1 - eps + (up(1 - eps) - F(1, 10 ** 11)) > F(191, 100))
two = F(125, 100) * 2 * up(tn) / (3 * (4 - tn) * F(68, 100) * F(191, 100))
ok("4/0.252 - 1 > 14.8", 4 / al - 1 > F(148, 10))
rest = F(125, 100) * F(2, 3) * up(tn * al) / (F(198, 100) * 3 * F(148, 10) * F(68, 100)) / (1 - up(al))
print(f"   the three parts: {float(one):.4f} + {float(two):.4f} + {float(rest):.4f} = {float(one + two + rest):.4f}")
ok("the sum is below 0.45", one + two + rest < F(45, 100))

print("5. Real numbers p_j below 2 (n = 2)")
r5 = D(5).sqrt()
both = []
for s in (1, -1):
    x = [(7 + s * r5) / 22, (15 - s * r5) / 110]
    assert equations([D(2), D(6)], x) < EPS and x[0] > x[1] > 0
    both.append(f"({x[0]:.5f}, {x[1]:.5f})")
print("   p = (sqrt 2, sqrt 6): two solutions x_1 > x_2 > 0 in the same order:", " and ".join(both))
ok("they are different", both[0] != both[1])

print("6. Planted errors: each of these false statements must be refused")
x = solve([D(4), D(9)])[0]
ok("a third equation for n = 2 fails", abs(sum((q ** 3 - 1) * v ** 3 for q, v in zip((D(4), D(9)), x)) - 1) > D("0.001"))
ok("the plain values 1/2 and 1/6 fail", equations([D(4), D(9)], [D(1) / 4, D(1) / 36]) > D("0.01"))
ok("the solution for (2, 3) fails for (3, 2)", equations([D(9), D(4)], x) > D("0.01"))
ok("the constant 0.29 is too small", full_check((2,) * 6)[0] > D("0.29"))
ok("the box lemma fails if the bound 1/2 is replaced by 3/5", H(F(3, 10), [F(1), F(3, 5), F(3, 20), F(9, 100)]) < 1)
ok("n = 2 with P = (2.9, 2.9) has a negative discriminant", 1 - F(4) / (F(19, 10) ** 2) < 0)
print("ALL CHECKS PASS")
