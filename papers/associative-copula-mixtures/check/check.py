"""Tests for the paper. Exact fractions unless a line says 'floating point' or 'decimal'. Tests, not proofs.
Wrong statements are planted; a test that does not notice its planted error fails."""
import bisect
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import product

random.seed(20261224)
failures = []


def report(name, ok, info=""):
    print(("ok      " if ok else "FAILED  ") + name + (": " + info if info else ""))
    if not ok:
        failures.append(name)


# ---------------------------------------------------------------- Lemma 3: layered matrices and flows
def compositions(n):
    for bits in product((0, 1), repeat=n - 1):
        cuts = [0] + [k + 1 for k in range(n - 1) if bits[k]] + [n]
        yield tuple(cuts)


def layered(cuts):
    n = cuts[-1]
    m = [[F(0)] * n for _ in range(n)]
    for a, b in zip(cuts, cuts[1:]):
        for k in range(a, b):
            m[k][a + b - 1 - k] = F(1)
    return m


def jumps(m):
    n = len(m)
    return {(i, j): m[i][j] - (m[i - 1][j + 1] if i > 0 and j < n - 1 else 0) for i in range(n) for j in range(i, n)}


def decompose(m):
    """Weights of layered matrices with sum m, or None. Cell (i,j), counted from 0, is an edge from node i to node j+1."""
    n = len(m)
    x = jumps(m)
    if min(x.values()) < 0:
        return None
    out, total = [], F(0)
    while total < 1:
        cuts = [0]
        while cuts[-1] < n:
            i = cuts[-1]
            j = next((j for j in range(i, n) if x[i, j] > 0), None)
            if j is None:
                return None
            cuts.append(j + 1)
        w = min(x[a, b - 1] for a, b in zip(cuts, cuts[1:]))
        for a, b in zip(cuts, cuts[1:]):
            x[a, b - 1] -= w
        out.append((w, tuple(cuts)))
        total += w
    return out


def combine(parts, n):
    m = [[F(0)] * n for _ in range(n)]
    for w, cuts in parts:
        l = layered(cuts)
        for i in range(n):
            for j in range(n):
                m[i][j] += w * l[i][j]
    return m


def cells(C, n):
    v = [[C(F(i, n), F(j, n)) for j in range(n + 1)] for i in range(n + 1)]
    return [[n * (v[i + 1][j + 1] - v[i][j + 1] - v[i + 1][j] + v[i][j]) for j in range(n)] for i in range(n)]


def efgm(t):
    return lambda u, v: u * v * (1 + t * (1 - u) * (1 - v))


def clayton1(u, v):
    return F(0) if u == 0 or v == 0 else u * v / (u + v - u * v)


ok = all(min(jumps(layered(c)).values()) >= 0 for n in range(1, 10) for c in compositions(n))
report("Lemma 3, only if: all layered matrices, n <= 9", ok)
ok = True
for _ in range(300):
    n = random.randint(2, 8)
    cs = list(compositions(n))
    ws = [random.randint(0, 9) for _ in range(6)]
    ws[0] += 1
    m = combine([(F(w, sum(ws)), random.choice(cs)) for w in ws], n)
    d = decompose(m)
    ok &= d is not None and combine(d, n) == m
report("Lemma 3, if: 300 random mixtures are found again exactly", ok)
ok = True
for C in (efgm(F(0)), efgm(F(1, 3)), efgm(F(1)), clayton1, min, lambda u, v: max(u + v - 1, F(0))):
    for n in (2, 3, 7, 12):
        m = cells(C, n)
        d = decompose(m)
        ok &= d is not None and combine(d, n) == m
report("Theorem 2: grid values of EFGM (0, 1/3, 1), Clayton 1, M, W are matched exactly for n = 2, 3, 7, 12", ok)
m = cells(efgm(F(0)), 3)
report("independence, n = 3: mean of the blocks 123, 1|23, 12|3",
       sorted(decompose(m)) == sorted([(F(1, 3), (0, 3)), (F(1, 3), (0, 1, 3)), (F(1, 3), (0, 2, 3))]))
report("EFGM, n = 3: x_22 = 4 theta/27", all(jumps(cells(efgm(t), 3))[1, 1] == 4 * t / 27 for t in (F(-1), F(-1, 9), F(1, 2))))
report("planted: EFGM with theta = -1/100 has no decomposition", decompose(cells(efgm(F(-1, 100)), 3)) is None)
bad = [[F(0), F(1), F(0)], [F(0), F(0), F(1)], [F(1), F(0), F(0)]]
x = jumps(bad)
report("planted: without symmetry the flow is not conserved", x[0, 0] != x[1, 1] + x[1, 2])


# ---------------------------------------------------------------- Theorem 6: the inequality on random associative copulas
class OrdinalSum:
    """Blocks (a, b, points, values): the generator is piecewise linear with these values, convex, decreasing to 0 at 1."""
    def __init__(self, blocks):
        self.blocks = blocks

    @staticmethod
    def phi(p, q, t):
        i = min(max(bisect.bisect_right(p, t) - 1, 0), len(p) - 2)
        return q[i] + (q[i + 1] - q[i]) * (t - p[i]) / (p[i + 1] - p[i])

    @staticmethod
    def psi(p, q, s):
        if s >= q[0]:
            return F(0)
        i = next(i for i in range(len(p) - 1) if q[i] >= s >= q[i + 1])
        return p[i] + (q[i] - s) * (p[i + 1] - p[i]) / (q[i] - q[i + 1])

    def __call__(self, u, v):
        for a, b, p, q in self.blocks:
            if a <= u <= b and a <= v <= b:
                return a + (b - a) * self.psi(p, q, self.phi(p, q, (u - a) / (b - a)) + self.phi(p, q, (v - a) / (b - a)))
        return min(u, v)

    def mean(self, h):
        """Integral of C(u, 1-h) du: the integrand is piecewise linear, and all its corners are listed."""
        v, corners = 1 - h, {F(0), F(1), 1 - h}
        for a, b, p, q in self.blocks:
            corners |= {a, b}
            if a <= v <= b:
                w = self.phi(p, q, (v - a) / (b - a))
                corners |= {a + (b - a) * t for t in p} | {a + (b - a) * self.psi(p, q, z - w) for z in q if z >= w}
        c = sorted(corners)
        return sum((y - x) * (self(x, v) + self(y, v)) / 2 for x, y in zip(c, c[1:]))


def random_generator():
    p = [F(0)] + [F(k, 60) for k in sorted(random.sample(range(1, 60), random.randint(1, 6)))] + [F(1)]
    slopes, s = [], F(random.randint(1, 30), 10)
    for _ in p[1:]:
        slopes.append(s)
        s += F(random.randint(0, 40), random.choice((1, 2, 10, 50)))
    slopes.reverse()
    q = [F(0)]
    for i in range(len(p) - 2, -1, -1):
        q.append(q[-1] + slopes[i] * (p[i + 1] - p[i]))
    return p, q[::-1]


def random_associative():
    k = random.choice((1, 1, 2, 3))
    ends = [0] + (sorted(random.sample(range(1, 40), 2 * k - 2)) if k > 1 else []) + [40]
    return OrdinalSum([(F(ends[2 * i], 40), F(ends[2 * i + 1], 40)) + random_generator() for i in range(k)])


def excess(C, h):
    return C(1 - h, 1 - h) - 1 + 2 * h


def Lam(C, J, h, with_e=True):
    return J(2 * h) - 2 * J(h) + F(1, 2) + ((1 + h) * excess(C, h) if with_e else 0) - h * h / 2


HS = (F(1, 50), F(1, 10), F(1, 3), F(1, 2))
sample = [random_associative() for _ in range(700)]
report("Theorem 6: Lambda_h >= 0 for 700 random ordinal sums, 4 values of h", all(Lam(C, C.mean, h) >= 0 for C in sample for h in HS))
ok = all(C.mean(2 * h) - 2 * C.mean(h) + F(1, 2) >= (h - excess(C, h)) ** 2 / 2 - excess(C, h) >= h * h / 2 - (1 + h) * excess(C, h)
         for C in sample if len(C.blocks) == 1 for h in HS)
report("Theorem 6: the stronger form (h-e)^2/2 - e for the Archimedean ones", ok)
report("planted: the inequality without the term (1+h)e is violated", any(Lam(C, C.mean, h, False) < 0 for C in sample for h in HS))
pts = [F(k, 24) for k in range(25)]
ok = all(C(C(u, v), w) == C(u, C(v, w)) for C in sample[:150] for u, v, w in [[random.choice(pts) for _ in range(3)] for _ in range(4)])
report("the random copulas are associative (600 random triples)", ok)


def J_poly(C):
    """Integral of C(u, 1-h) du for C a polynomial of degree 2 in u (Simpson's rule is exact)."""
    return lambda h: (C(F(0), 1 - h) + 4 * C(F(1, 2), 1 - h) + C(F(1), 1 - h)) / 6


ok = all(Lam(efgm(t), J_poly(efgm(t)), h) == h * h * (F(1, 2) + 2 * t / 3 + (1 - t) * h - t * h * h + t * h ** 3)
         for t in (F(-1), F(-4, 5), F(-3, 4), F(0), F(2, 7)) for h in HS + (F(1, 20), F(1, 7)))
report("Corollary 8: the formula for EFGM", ok)
val = Lam(efgm(F(-1)), J_poly(efgm(F(-1))), F(1, 20))
report("Corollary 8: theta = -1, h = 1/20", val == F(-1543, 9600000), str(val))
val = Lam(efgm(F(-76, 100)), J_poly(efgm(F(-76, 100))), F(1, 1000))
report("Corollary 8: theta = -0.76, h = 1/1000 is negative", val < 0)
report("planted: at theta = -3/4 there is no violation", not any(Lam(efgm(F(-3, 4)), J_poly(efgm(F(-3, 4))), F(k, 200)) < 0 for k in range(1, 101)))


# ---------------------------------------------------------------- Proposition 9, in Q(sqrt 2)
class R2:
    """a + b sqrt 2 with fractions a, b."""
    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, R2) else R2(x)

    def __add__(self, o):
        o = R2.of(o)
        return R2(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return R2(-self.a, -self.b)

    def __sub__(self, o):
        return self + -R2.of(o)

    def __rsub__(self, o):
        return R2.of(o) - self

    def __mul__(self, o):
        o = R2.of(o)
        return R2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return int(a > 0 or b > 0)
        if a <= 0 and b <= 0:
            return -1
        big = a * a - 2 * b * b
        return (1 if big > 0 else -1) if a > 0 else (1 if big < 0 else -1)


B, LAM = R2(-1, 1), R2(0, F(4, 7))


def residual(tau, S, P):
    """(1+bP)^3 r and (1+bP)^4 dr/dP for r = density of EFGM_(-tau) minus lam d_b; the factors are positive."""
    k = 1 + B * P
    c = 1 - tau * (1 - 2 * S + 4 * P)
    r = c * k * k * k - LAM * (1 - B + 2 * S * B - P * B * (1 - B))
    dr = -4 * tau * k * k * k * k + LAM * B * (4 * (1 - B) + 6 * S * B - 2 * P * B * (1 - B))
    return r, dr


def inside(tau, n=40):
    good = True
    for i in range(n + 1):
        for j in range(i + 1):
            x, y = F(i, n), F(j, n)
            r, dr = residual(tau, x + y, x * y)
            good &= r.sign() >= 0 and dr.sign() >= 0
    return good


report("Proposition 9: r >= 0 and dr/dP >= 0 at 861 rational points, exact in Q(sqrt 2)", inside(F(1, 7)))
report("Proposition 9: equality in both conditions at the corners",
       residual(F(1, 7), F(1), F(0))[0].sign() == 0 and residual(F(1, 7), F(2), F(1))[1].sign() == 0)
report("planted: theta = -0.143 fails with the same b and lambda", not inside(F(143, 1000)))


def bound(b):
    return b * (b + 2) / (2 * (1 + b) ** 4)


report("limit of the method: b(b+2)/(2(1+b)^4) <= 1/8 on a grid", all(bound(F(k, 500)) <= F(1, 8) for k in range(501)))


# ---------------------------------------------------------------- Table 1
def dclayton(t):
    return lambda u, v: (1 + t) * (u * v) ** (-1 - t) * max(u ** -t + v ** -t - 1, D0) ** (-2 - 1 / t) if u ** -t + v ** -t > 1 else D0


def dgumbel(a):
    def d(u, v):
        x, y = -u.ln(), -v.ln()
        r = (x ** a + y ** a) ** (1 / a)
        return (-r).exp() * (x * y) ** (a - 1) * r ** (1 - 2 * a) * (r + a - 1) / (u * v)
    return d


def dfrank(a):
    def d(u, v):
        k = 1 - (-a).exp()
        return a * k * (-a * (u + v)).exp() / (k - (1 - (-a * u).exp()) * (1 - (-a * v).exp())) ** 2
    return d


def damh(A):
    def d(u, v):
        b, S, P = -A, 2 - u - v, (1 - u) * (1 - v)
        return (1 - b + 2 * b * S - b * (1 - b) * P) / (1 + b * P) ** 3
    return d


getcontext().prec = 40
D0, EPS = Decimal(0), Decimal(10) ** -30


def grows(d):
    """Does the density grow towards the diagonal, on lines in the middle and very near both corners?"""
    sums = [Decimal(k) / 12 for k in range(1, 24)] + [Decimal(2) * Decimal(10) ** -k for k in (3, 6, 9)] + [2 - 2 * Decimal(10) ** -k for k in (3, 6)]
    for s in sums:
        lo = max(D0, s - 1)
        vals = [d(u, s - u) for u in (lo + (s / 2 - lo) * Decimal(k) / 16 for k in range(1, 17))]
        if any(q < p - EPS * (1 + p) for p, q in zip(vals, vals[1:])):
            return False
    return True


table = [("Clayton", dclayton, "-0.9 -0.5 -0.1 0.1 0.3 0.45", "0.5 0.6 0.9 1 1.5 4"),
         ("Gumbel", dgumbel, "1.1 1.5 2 4", ""),
         ("Frank", dfrank, "-8 -1 -0.1", "0.1 1 8"),
         ("Ali-Mikhail-Haq", damh, "-1 -0.5 -0.1", "0.1 0.5 1")]
for name, make, outside, within in table:
    ok = not any(grows(make(Decimal(t))) for t in outside.split()) and all(grows(make(Decimal(t))) for t in within.split())
    report("Table 1, decimal, 40 digits: " + name, ok, "out " + (outside or "-") + "; in " + (within or "-"))
report("planted: Clayton 0.45 is not taken for a member", not grows(dclayton(Decimal("0.45"))))


def gumbel2(u, v):
    return D0 if u == 0 or v == 0 else (-((u.ln() ** 2 + v.ln() ** 2).sqrt())).exp()


def gumbel_jump(n, i, j):
    """n times (mass of cell (i,j) - mass of cell (i-1,j+1)), cells counted from 1."""
    def m(i, j):
        if i < 1 or j > n:
            return D0
        p = [Decimal(k) / n for k in (i - 1, i, j - 1, j)]
        return n * (gumbel2(p[1], p[3]) - gumbel2(p[0], p[3]) - gumbel2(p[1], p[2]) + gumbel2(p[0], p[2]))
    return m(i, j) - m(i - 1, j + 1)


report("Gumbel 2, decimal: all x_ij > 0 for n = 12", all(gumbel_jump(12, i, j) > EPS for i in range(1, 13) for j in range(i, 13)))
val = gumbel_jump(200, 2, 2)
report("Gumbel 2, decimal: x_22 < 0 for n = 200", val < -Decimal(10) ** -6, "{:.4e}".format(val))


# ---------------------------------------------------------------- Section 5: the copula of Zixuan He
R = (F(1, 5), F(1, 4), F(3, 10), F(1))


def psi(s):
    return F(4, 7) * sum(max(r - s, F(0)) for r in R)


vals = {F(0): F(1), F(9, 40): F(1, 2), F(9, 20): F(11, 35), F(9, 10): F(2, 35), F(33, 40): F(1, 10), F(1): F(0)}
report("Section 5: the values of psi", all(psi(s) == w for s, w in vals.items()))
corner = sorted(set(R[:3]) | {F(0), F(1)})
He = OrdinalSum([(F(0), F(1), [psi(s) for s in reversed(corner)], list(reversed(corner)))])
report("Section 5: the copula is associative and satisfies Lambda_h >= 0",
       all(Lam(He, He.mean, h) >= 0 for h in HS)
       and all(He(He(u, v), w) == He(u, He(v, w)) for u, v, w in product([F(k, 10) for k in range(11)], repeat=3)))

E, J1 = F(1, 200), (F(11, 100), F(13, 100))


def loop(r1, r2, r3, x1):
    y1, y2 = r1 - x1, r2 - x1
    x2 = r3 - y2
    y3 = r1 - x2
    x3 = r2 - y3
    return [(1, x1, y1), (-1, x1, y2), (1, x2, y2), (-1, x2, y3), (1, x3, y3), (-1, x3, y1)]


def loop_ok(r1, r2, r3, x1):
    z = loop(r1, r2, r3, x1)
    marg = {}
    for s, x, y in z:
        for key in (("x", x), ("y", y)):
            marg[key] = marg.get(key, 0) + s
    return (all(v == 0 for v in marg.values()) and [x + y for _, x, y in z] == [r1, r2, r3, r1, r2, r3]
            and min(min(x, y) for _, x, y in z) >= E and F(15, 100) <= z[2][1] <= F(19, 100) and F(20, 100) <= z[4][1] <= F(24, 100))


corners = list(product((R[0] - E, R[0] + E), (R[1] - E, R[1] + E), (R[2] - E, R[2] + E), J1))
report("Section 5: the loop at the 16 corners of the parameter box (all conditions are affine)", all(loop_ok(*c) for c in corners))
report("planted: with the third line at 1/3 the bounds of the loop fail", not all(loop_ok(a, b, F(1, 3), x) for a, b, _, x in corners))

# the reflection step: gamma(s) = 1 - m(1-s) on [3/10,1] and gamma(s) = ms on [0,7/10] agree only for m = 1
agree = [m for m in (F(k, 20) for k in range(1, 41)) if all(1 - m * (1 - s) == m * s for s in (F(3, 10), F(1, 2), F(7, 10)))]
report("Section 5, Step 1: the two formulas agree only for m = 1", agree == [F(1)])

print("CHECK FAILED: " + "; ".join(failures) if failures else "ALL TESTS PASS")
sys.exit(1 if failures else 0)
