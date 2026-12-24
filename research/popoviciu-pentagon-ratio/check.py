"""Checks for PROOF.md and for the hand part of MAXIMUM.md: the inner pentagon of a convex pentagon with division ratio k.
Everything is exact: fractions, and numbers a + b*phi with fractions a, b, where phi = (1 + sqrt 5)/2.
Decimals are only printed. Standard Python, no packages. Run: python3 check.py"""
import random
from fractions import Fraction as F

random.seed(20261224)


# ---------- geometry ----------
def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def minus(P, Q):
    return P[0] - Q[0], P[1] - Q[1]


def on(P, Q, t):
    """the point P + t (Q - P)"""
    return P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])


def double_area(P):
    return sum(cross(P[i], P[(i + 1) % 5]) for i in range(5))


def inner(P, k):
    """vertices A, B, C, D, E in counterclockwise order; A1 on AB with |AA1| : |A1B| = k, and so on;
    result: the points where neighbours among the lines AB1, BC1, CD1, DE1, EA1 meet"""
    t = k / (k + 1)
    M = [on(P[(i + 1) % 5], P[(i + 2) % 5], t) for i in range(5)]     # B1, C1, D1, E1, A1
    out = []
    for i in range(5):
        j = (i + 1) % 5
        a, b = minus(M[i], P[i]), minus(M[j], P[j])
        s = cross(minus(P[j], P[i]), b) / cross(a, b)
        X = on(P[i], M[i], s)
        assert cross(a, minus(X, P[i])) == 0 == cross(b, minus(X, P[j]))
        out.append(X)
    return out


def ratio(P, k):
    return double_area(inner(P, k)) / double_area(P)


def convex(P, strict=True):
    v = [cross(minus(P[(i + 1) % 5], P[i]), minus(P[j], P[i])) for i in range(5) for j in range(5)
         if j not in (i, (i + 1) % 5)]
    return all(x > 0 for x in v) if strict else all(x >= 0 for x in v)


def param(b, c, u, v):
    """the parametrisation of the paper: E = (0,0), B = (1,0), C = (0,1), A = (a,-b), D = (-c,d)"""
    return [(b + u / (1 + u), -b), (F(1), F(0)), (F(0), F(1)), (-c, c + v / (1 + v)), (F(0), F(0))]


# ---------- the polynomial (7), written for y = (k+1)^2 x ----------
def ABC(k):
    return 11 * k * k + 5 * k - 3, k**4 + 10 * k**3 + 19 * k * k + 10 * k - 3, k**3 + 8 * k * k + 5 * k - 1


def poly(k, y):
    a, b, c = ABC(k)
    return y**3 + a * y * y - b * y + c


def below(k, x):
    """is x < M(k)?  Only one root y of the polynomial is > 1 (PROOF.md, Section 2)"""
    y = (k + 1)**2 * x
    assert poly(k, F(1)) < 0 < y - 1
    return poly(k, y) < 0


def M(k, bits=60):
    lo, hi = 1 / (k + 1)**2, F(1)
    for _ in range(bits):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if below(k, m) else (lo, m)
    return lo


# ---------- numbers a + b phi ----------
class Z:
    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(s, o):
        o = o if isinstance(o, Z) else Z(o)
        return Z(s.a + o.a, s.b + o.b)

    def __mul__(s, o):
        o = o if isinstance(o, Z) else Z(o)
        return Z(s.a * o.a + s.b * o.b, s.a * o.b + s.b * o.a + s.b * o.b)

    def __neg__(s):
        return Z(-s.a, -s.b)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, Z) else Z(o)))

    def __rsub__(s, o):
        return Z(o) - s

    __radd__, __rmul__ = __add__, __mul__

    def __truediv__(s, o):
        o = o if isinstance(o, Z) else Z(o)
        n = o.a * o.a + o.a * o.b - o.b * o.b
        return s * Z((o.a + o.b) / n, -o.b / n)

    def __rtruediv__(s, o):
        return Z(o) / s

    def __pow__(s, n):
        r = Z(1)
        for _ in range(n):
            r = r * s
        return r

    def sign(s):
        """sign of a + b phi: with 2(a + b phi) = p + q sqrt 5"""
        p, q = 2 * s.a + s.b, s.b
        if p * q >= 0:
            return (p + q > 0) - (p + q < 0)
        return (1 if p > 0 else -1) * (1 if p * p > 5 * q * q else -1)

    def __eq__(s, o):
        return (s - o).sign() == 0

    def __gt__(s, o):
        return (s - o).sign() > 0

    def __lt__(s, o):
        return (s - o).sign() < 0

    def __ge__(s, o):
        return (s - o).sign() >= 0

    def __float__(s):
        return float(s.a) + float(s.b) * (1 + 5**.5) / 2


phi = Z(0, 1)


def regular(k):
    return (k + phi)**2 / (phi**2 * (phi**2 * (k * (k + 1)) + 1))


# ---------- 1. the same figure as in the paper ----------
def paper4(b, c, u, v, k):
    a, d = b + u / (1 + u), c + v / (1 + v)
    T = a * d - b * c
    D1, D2 = (b + d) * k * k + (T + d) * k + T, (a + c) * k * k - (T - a - 2 * c) * k + c
    D3, D5 = (b + 1) * k * k + (a + b) * k + b, (c + 1) * k * k + (c - d + 2) * k + c - d + 1
    D4 = (T - b - c - 1) * k * k + (T + a - 2 * b - d - 1) * k + a - b - 1
    H, L = a * (d - c - 1) * k * k + (T - b - d) * k + a - b - 1, (-T + a + c) * k + c
    N1, N2 = T * (-T * k * k + d * (T - a - c) * k - c * d) * (a + k) * k, b * c * T * L * k
    N3, N4 = (a - b - 1) * (a + k) * (a * k + b) * (d * k + 1) * k, b * (a * k + b) * H
    N5, N6 = H * (d * k + 1) * (c - d + k + 1), (a - b - 1) * c * (c - d + 1) * (d * k + 1) * k * k
    N7, N8 = c * (d - c - 1) * (T * k * k - d * (T - a - c) * k + c * d) * k, c * (d * k + 1) * (c - d + k + 1) * L
    return ((N1 + N2) / (D1 * D2) + (N3 + N4) / (D3 * D4) + (N5 + N6) / (D4 * D5) + (N7 + N8) / (D5 * D2)) / (1 + b + c)


def paper6(u, v, k):
    n = (u * v * k**3 + (u * u * v + u * v * v + u * u + 3 * u * v + v * v + 2 * u) * k * k
         + (2 * u * v * v + 3 * u * v + 2 * v * v + u + 2 * v) * k + (u * v * v + 2 * u * v + v * v + u + 2 * v + 1))
    return n / ((u + 1) * (v + 1) * ((u + v + 1) * k**3 + (u + 3 * v + 2) * k * k + (3 * v + 2) * k + v + 1))


def by_ears(P, k):
    """formula (2) of PROOF.md"""
    S, t = double_area(P), k / (k + 1)
    a = [cross(minus(P[i], P[i - 1]), minus(P[(i + 1) % 5], P[i])) / S for i in range(5)]
    assert sum(a) - sum(a[i] * a[(i + 1) % 5] for i in range(5)) == 1
    N = [t * (1 - a[(j + 3) % 5]) + (1 - t) * a[j] - t * (1 - t) * a[(j + 1) % 5] for j in range(5)]
    assert min(N) > 0
    return 1 - t + t * sum(a[j] * a[(j + 1) % 5] * (t * t / N[j] - 1) for j in range(5))


def rnd():
    return F(random.randint(1, 40), random.randint(1, 15))


for _ in range(300):
    b, c, u, v, k = (rnd() for _ in range(5))
    P = param(b, c, u, v)
    assert convex(P) and convex(inner(P, k))
    assert ratio(P, k) == paper4(b, c, u, v, k) == by_ears(P, k) > 1 / ((k + 1) * (k * k + k + 1))
    assert ratio(param(F(0), F(0), u, v), k) == paper6(u, v, k)
m1 = M(F(1))
assert F(5090293, 10**7) < m1 < F(5090294, 10**7)
print("1. 300 random pentagons: direct computation = formula (4) of the paper = formula (2) of PROOF.md;"
      " degenerate ones = formula (6)")
print(f"   M(1) = {float(m1):.7f}, as in the paper")

# ---------- 2. the integer pentagon ----------
pent = [(F(x), F(y)) for x, y in ((2, -1), (2, 0), (0, 2), (-1, 2), (0, 0))]
assert convex(pent) and double_area(pent) == 8
Q = inner(pent, F(6))
pieces = [cross(Q[i], Q[(i + 1) % 5]) for i in range(5)]
r6 = ratio(pent, F(6))
assert r6 == F(2392361, 12102338) and sum(pieces) == 8 * r6
print("2. k = 6, pentagon (2,-1) (2,0) (0,2) (-1,2) (0,0): corners of the inner pentagon",
      " ".join(f"({x}, {y})" for x, y in Q))
print("   twice its area:", " + ".join(map(str, pieces)), f"= {float(sum(pieces)):.5f}")
print(f"   s/S = {r6} = {float(r6):.5f}, M(6) = {float(M(F(6))):.5f}")
B1, C1, D1, E1, A1 = (on(pent[(i + 1) % 5], pent[(i + 2) % 5], F(6, 7)) for i in range(5))
for (a, b, c), V, X in (((19, 12, 26), pent[0], B1), ((7, 10, 14), pent[1], C1), ((-12, 1, 2), pent[2], D1),
                        ((20, 19, 18), pent[3], E1), ((1, 14, 0), pent[4], A1)):
    assert a * V[0] + b * V[1] == c == a * X[0] + b * X[1]             # the five lines in README.md
assert 3 * 5**2 + 2 * 423 * 5 - 4197 > 0                               # the polynomial increases for y >= 5
assert not below(F(6), r6) and [ABC(F(6))[i] for i in range(3)] == [423, 4197, 533]
assert poly(F(6), F(96, 10)) == F(13777, 125) and F(96, 10) / 49 < F(1960, 10**4) < r6
W = (612, 3924, 10441, 15604, 14694, 9053, 3608, 860, 96)


def value(coeffs, x):
    r = 0
    for c in coeffs:
        r = r * x + c
    return r


def example(k):
    q = k * k
    return value(W, k) / (8 * (3 * q + 3 * k + 1) * (5 * q + 5 * k + 2) * (6 * q + 5 * k + 2) * (6 * q + 7 * k + 3))


for _ in range(60):
    k = rnd()
    assert ratio(pent, k) == example(k)


# polynomials in z (and d) as dictionaries {(i, j): coefficient of z^i d^j}
def pmul(p, q):
    r = {}
    for (i, j), a in p.items():
        for (m, n), b in q.items():
            r[i + m, j + n] = r.get((i + m, j + n), 0) + a * b
    return r


def psum(*ps):
    r = {}
    for c, p in ps:
        for e, a in p.items():
            r[e] = r.get(e, 0) + c * a
    return {e: a for e, a in r.items() if a}


def ppow(p, n):
    r = {(0, 0): F(1)}
    for _ in range(n):
        r = pmul(r, p)
    return r


def sub(coeffs, K):
    r = {}
    for c in coeffs:
        r = psum((1, pmul(r, K)), (1, {(0, 0): F(c)}))
    return r


K = {(1, 0): F(1), (0, 0): F(6)}                                       # k = 6 + z
K1 = psum((1, K), (1, {(0, 0): F(1)}))
low = sub((7, 17), K)                                                  # l(k) = (7k + 17)/(50k)
den = pmul(pmul(sub((3, 3, 1), K), sub((5, 5, 2), K)), pmul(sub((6, 5, 2), K), sub((6, 7, 3), K)))
first = psum((50, pmul(K, sub(W, K))), (-8, pmul(den, low)))
assert all(c > 0 for c in first.values()) and len(first) == 10
X = psum((1, low), (50, pmul(K, {(0, 1): F(1)})))                      # x = l(k) + d, times 50k
c50 = psum((50, K))
second = psum((1, pmul(ppow(K1, 6), ppow(X, 3))),
              (1, pmul(pmul(sub((11, 5, -3), K), ppow(K1, 4)), pmul(ppow(X, 2), c50))),
              (-1, pmul(pmul(sub((1, 10, 19, 10, -3), K), ppow(K1, 2)), pmul(X, ppow(c50, 2)))),
              (1, pmul(sub((1, 8, 5, -1), K), ppow(c50, 3))))
assert all(c > 0 for e, c in second.items()) and second[0, 0] > 0
print(f"   all k >= 6: M(k) < (7k + 17)/(50k) < s/S; the two polynomials have {len(second)} and {len(first)} terms,"
      " all coefficients positive")

# ---------- 3. the regular pentagon ----------
g = 1 / phi
reg = [(Z(1), -g), (Z(1), Z(0)), (Z(0), Z(1)), (-g, Z(1)), (Z(0), Z(0))]
assert all(cross(minus(reg[(i + 1) % 5], reg[i - 1]), minus(reg[i - 2], reg[(i + 2) % 5])) == 0 for i in range(5))
G = [Z(8, 2), Z(24, 10), Z(-42, -80), Z(-388, -592), Z(-893, -1384), Z(-1077, -1707), Z(-770, -1266), Z(-330, -572),
     Z(-82, -145), Z(-10, -15)]
assert [c.sign() for c in G] == [1, 1] + [-1] * 8


def Gv(k):
    r = Z(0)
    for c in G:
        r = r * k + c
    return r


for k in [F(n) for n in range(1, 31)]:                                 # both sides have degree at most 12 in k
    R = regular(k)
    if k < 13:
        assert ratio([(Z(1) * x, Z(1) * y) for x, y in reg], k) == R
    a, b, c = ABC(k)
    y = R * (k + 1)**2
    assert phi**4 * (phi**2 * (k * (k + 1)) + 1)**3 * (y**3 + y * y * a - y * b + c) == Gv(k) * k**3
k0 = F(544356, 10**5), F(544357, 10**5)
assert Gv(k0[0]).sign() == -1 and Gv(k0[1]).sign() == 1
print("3. regular pentagon: s/S = (k + phi)^2/(phi^2 (phi^2 k(k+1) + 1)); equal to M(k) only at k0, 5.44356 < k0 < 5.44357")
print("   k: M(k), regular:", "; ".join(f"{k}: {float(M(F(k))):.5f} {float(regular(F(k))):.5f}"
                                         for k in (1, 2, 3, 4, 5, 6, 7, 10, 20, 100)))
assert all((regular(F(k)) > M(F(k))) == (k >= 6) for k in range(1, 40))
for k, m, s in ((1, "0.50903", "0.41982"), (2, "0.35608", "0.29925"), (3, "0.28351", "0.25129"), (4, "0.24157", "0.22593"),
                (5, "0.21439", "0.21033"), (6, "0.19538", "0.19978"), (7, "0.18137", "0.19219"), (10, "0.15524", "0.17841"),
                (20, "0.12335", "0.16220")):                           # the table in README.md
    assert (f"{float(M(F(k))):.5f}", f"{float(regular(F(k))):.5f}") == (m, s)
root5 = 2 * phi - 1                                                    # the two limits for large k
assert 1 / phi**4 == (7 - 3 * root5) / 2 and 1 / phi**5 == (5 * root5 - 11) / 2
r = 1 / phi**2
assert (1 - r)**3 * (1 - r - 2 * r**2 + r**3) == 1 / phi**5
assert (f"{float(1 / phi**5):.5f}", f"{float(1 / phi**4):.5f}") == ("0.09017", "0.14590")

# ---------- 4. the pentagon of the paper is no longer a local maximum ----------
Hc = (1, -12, 58, -144, 192, -124, 15, 18, -1, -1)
r1 = F(28525318, 10**8), F(28525319, 10**8)


def pol_rem(p, q):
    p = p[:]
    while len(p) >= len(q):
        c = p[0] / q[0]
        p = [x - c * y for x, y in zip(p, q + [0] * (len(p) - len(q)))][1:]
    while p and p[0] == 0:
        p = p[1:]
    return p


def sturm(p, lo, hi):
    """number of roots in (lo, hi]"""
    s = [[F(c) for c in p], [F(c * (len(p) - 1 - i)) for i, c in enumerate(p[:-1])]]
    while True:
        r = pol_rem(s[-2], s[-1])
        if not r:
            break
        s.append([-c for c in r])

    def changes(x):
        v = [w for w in (value(q, x) for q in s) if w]
        return sum(a * b < 0 for a, b in zip(v, v[1:]))
    return changes(lo) - changes(hi)


assert sturm(Hc, F(0), F(382, 1000)) == 1 and value(Hc, r1[0]) < 0 < value(Hc, r1[1])
Ac = (3, -25, 78, -109, 59, 0, -3)                                     # the same for the vertex A
assert sturm(Ac, F(0), F(382, 1000)) == 1 and value(Ac, F(30445, 10**5)) < 0 < value(Ac, F(30446, 10**5))


def at(r):
    t = r * (2 - r)**2
    return t, t / (1 - t), 1 / (t * r) - 1, (1 - r) * (3 - r)


k1 = [at(r)[1] for r in r1]
assert F(520139, 10**5) < k1[0] < k1[1] < F(520141, 10**5)
eps = F(1, 10**12)
for n in range(1, 95):
    r = F(4 * n, 1000)
    t, k, u, v = at(r)
    top = (1 - r)**3 * (1 - r - 2 * r**2 + r**3)
    y = (k + 1)**2 * top
    assert poly(k, y) == 0 and y > 1                                   # so this is M(k)
    P0, P1 = param(F(0), F(0), u, v), param(F(0), eps, u, v)
    assert ratio(P0, k) == top and convex(P1, strict=False)
    slope = (ratio(P1, k) - top) / eps
    rate = t * (1 - r) * value(Hc, r) / (r**5 - 8 * r**4 + 23 * r**3 - 28 * r**2 + 12 * r + 1)
    assert abs(slope - rate) < F(1, 10**6) and (slope > 0) == (k > k1[1])
    assert (ratio(param(eps, F(0), u, v), k) > top) == (value(Ac, r) > 0) == (k > F(7017, 1000))     # vertex A
print(f"4. M(k) and the pentagon of the paper from one number r; pushing D outward makes s/S larger exactly for k > k1,"
      " 5.20139 < k1 < 5.20141 (94 values of r)")

# ---------- 5. neither the paper's pentagon nor the regular one ----------
third = [(F(x), F(y)) for x, y in ((7, 0), (10, 0), (0, 10), (-1, 8), (0, 0))]
assert convex(third, strict=False)
print("5. pentagon (7,0) (10,0) (0,10) (-1,8) (0,0):")
for k in (F(21, 4), F(27, 5)):
    q = ratio(third, k)
    assert q > M(k) and not below(k, q) and Z(q) > regular(k)
    print(f"   k = {k}: s/S = {q} = {float(q):.6f}, M(k) = {float(M(k)):.6f}, regular {float(regular(k)):.6f}")
near = [(F(7), F(-1, 1000)), (F(10), F(0)), (F(0), F(10)), (F(-1), F(8)), (F(0), F(0))]
assert convex(near) and not below(F(27, 5), ratio(near, F(27, 5))) and Z(ratio(near, F(27, 5))) > regular(F(27, 5))
print(f"   the same for the proper pentagon with (7, -1/1000) in place of (7,0), k = 27/5: {float(ratio(near, F(27, 5))):.6f}")
q = ratio([(F(14), F(0)), (F(19), F(0)), (F(0), F(19)), (F(-1), F(14)), (F(0), F(0))], F(26, 5))
assert not below(F(26, 5), q) and Z(q) > regular(F(26, 5)) and F(26, 5) < k1[0]
print(f"   (14,0) (19,0) (0,19) (-1,14) (0,0), k = 26/5 < k1: {float(q):.6f}, M(k) = {float(M(F(26, 5))):.6f}")

# ---------- 6. the parts of MAXIMUM.md that can be tested with fractions ----------
def ears_of(P):
    return [cross(minus(P[i], P[i - 1]), minus(P[(i + 1) % 5], P[i])) / double_area(P) for i in range(5)]


def Nj(a, t, j):
    return t * (1 - a[(j + 3) % 5]) + (1 - t) * a[j] - t * (1 - t) * a[(j + 1) % 5]


def f_of(a, t):
    return sum(a[j] * a[(j + 1) % 5] * (t * t / Nj(a, t, j) - 1) for j in range(5))


def one_on_a_side(al, p, q):
    """the pentagon of Section 6 with the ears alpha, e, 0, p, q; order A, B, C, D, E"""
    E, B, lam = ((1 - al) / q, al / q), (F(0), F(1)), p / (1 - al)
    return [on(B, E, lam), B, (F(0), F(0)), (F(1), F(0)), E]


for _ in range(300):
    P, k = param(*(rnd() for _ in range(4))), rnd()
    t, a = k / (k + 1), ears_of(P)
    n = min(range(5), key=lambda j: a[j] + a[(j + 2) % 5])
    a = a[n:] + a[:n]                                                  # cyclic change of the names
    al, e, be, p, q = a
    assert e == ((1 - p) * (1 - q) - al * (1 - q) - be * (1 - p)) / (1 - al - be)
    assert al + be <= F(4, 5) and al <= q and be <= p and al + be <= min(e + p, e + q) and max(al + p, be + q, e + p, e + q) <= 1
    for j in range(5):
        x, y, z = a[j], a[(j + 1) % 5], a[(j + 3) % 5]
        assert Nj(a, t, j) >= t * t * (1 - z) and Nj(a, t, j) > x + t * t * y - t * x * y
        assert x * y * (t * t / Nj(a, t, j) - 1) <= min(x, y)
    assert ratio(P, k) == 1 - t + t * f_of(a, t)
    al, q, p = F(random.randint(1, 9), 10), F(random.randint(1, 9), 10), 0
    p = (1 - al) * F(random.randint(1, 9), 10)
    P = one_on_a_side(al, p, q)                                        # A = V2, B = V3, C = V4, D = V0, E = V1
    e = ((1 - p) * (1 - q) - al * (1 - q)) / (1 - al)
    assert convex(P, strict=False) and ears_of(P) == [0, p, q, al, e]
ends = [F(n, 2**26) for n in (835584, 19121466, 19121528, 19393382, 19393439, 25633307)]
ks = [at(r)[1] for r in ends[:5]]
assert at(ends[0])[0] < F(1, 20) and Z(ends[5]) > 1 / phi**2
assert F(517725, 10**5) < ks[1] < ks[2] < F(517732, 10**5) and F(549445, 10**5) < ks[3] < ks[4] < F(549452, 10**5)
for r in ends[1:5]:
    t, k = at(r)[:2]
    assert not below(k, 1 - t + t * r * r * (1 - r)) and below(k, 1 - t + t * r * r * (1 - r) - F(1, 10**20))
top = []
for k, x in ((ks[2], (F(369625, 10**7), F(2490726, 10**7), F(3124815, 10**7))),
             (F(53, 10), (F(751, 10**4), F(2633, 10**4), F(2878, 10**4))),
             (ks[3], (F(1034992, 10**7), F(2765345, 10**7), F(2714693, 10**7)))):
    q = ratio(one_on_a_side(*x), k)
    assert not below(k, q) and Z(q) > regular(k)
    top.append(f"k = {float(k):.6f}: {float(q):.8f} > {max(float(M(k)), float(regular(k))):.8f}")
m1, m2 = F(1, 20), F(525, 10**4)                                       # the numbers in Lemma 4
assert m1 + m1**2 == m2 and m2 / (1 - m1 * m2) < F(527, 10**4) and m2**2 / (1 - m1) < F(3, 1000) and F(56, 1000) < F(1, 16)
print("6. MAXIMUM.md: set-up tested for 300 random pentagons; pentagons with one vertex on a side that beat both others:")
print("   " + "; ".join(top))

# ---------- 7. planted errors ----------
caught = 0
caught += below(F(5), ratio(pent, F(5)))                               # the integer pentagon does not work for k = 5
caught += regular(F(5)) < M(F(5))                                      # nor does the regular one
caught += not (regular(F(27, 5)) > M(F(27, 5)))
caught += ratio(third[::-1], F(27, 5)) != ratio(third, F(27, 5))       # the other direction is another figure
caught += ratio(pent, F(1, 6)) != r6                                   # and so is the ratio 1 : k
caught += poly(F(6), F(95, 10)) < 0                                    # 9.5/49 is below M(6)
assert caught == 6
print("7. 6 planted errors are caught")
print("ALL TESTS PASS")
