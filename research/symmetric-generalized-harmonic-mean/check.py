"""Exact checks for "The generalized harmonic mean can be symmetric without being the harmonic mean".

Only the standard library is used. Parts 1 to 7 are exact (whole numbers and fractions);
part 8 is a numerical test with 50 decimal places. The numbers (1), (2), ... and the
step numbers are those of PROOF.md. The program stops with an error if a check fails.
"""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
import random

getcontext().prec = 50
random.seed(2026)


def need(condition, text):
    if not condition:
        raise SystemExit("ERROR: " + text)


# ---------- polynomials with fractions as coefficients (negative exponents are allowed) ----------
class P:
    def __init__(self, terms=None):
        self.t = {k: v for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def make(a):
        return a if isinstance(a, P) else P({(): F(a)})

    def __add__(self, other):
        t = dict(self.t)
        for k, v in P.make(other).t.items():
            t[k] = t.get(k, 0) + v
        return P(t)

    def __neg__(self):
        return P({k: -v for k, v in self.t.items()})

    def __sub__(self, other):
        return self + (-P.make(other))

    def __rsub__(self, other):
        return P.make(other) - self

    def __mul__(self, other):
        t = {}
        for k1, v1 in self.t.items():
            for k2, v2 in P.make(other).t.items():
                e = dict(k1)
                for name, n in k2:
                    e[name] = e.get(name, 0) + n
                k = tuple(sorted((a, n) for a, n in e.items() if n != 0))
                t[k] = t.get(k, 0) + v1 * v2
        return P(t)

    __radd__, __rmul__ = __add__, __mul__

    def __pow__(self, n):
        r = P.make(1)
        for _ in range(n):
            r = r * self
        return r

    def d(self, name):
        """Derivative with respect to one variable."""
        t = {}
        for k, v in self.t.items():
            e = dict(k)
            n = e.get(name, 0)
            if n:
                e[name] = n - 1
                kk = tuple(sorted((a, m) for a, m in e.items() if m != 0))
                t[kk] = t.get(kk, 0) + v * n
        return P(t)

    def coeff(self, name, n):
        t = {}
        for k, v in self.t.items():
            e = dict(k)
            if e.pop(name, 0) == n:
                t[tuple(sorted(e.items()))] = v
        return P(t)

    def at(self, **values):
        t = P()
        for k, v in self.t.items():
            c, rest = v, []
            for a, n in k:
                if a in values:
                    c = c * F(values[a]) ** n
                else:
                    rest.append((a, n))
            t = t + P({tuple(rest): c})
        return t

    def zero(self):
        return not self.t

    def number(self):
        need(set(self.t) <= {()}, "a number was expected")
        return self.t.get((), F(0))


def var(name, n=1):
    return P({((name, n),): F(1)})


q = var("q")

# ---------- 1. the example, exactly ----------
# A form (a, b, c, d) means a*log x + b*log y + c*x + d*y (constants are left out).


def lin(*parts):
    return tuple(sum((F(s) * v[i] for s, v in parts), F(0)) for i in range(4))


lx, ly, X, Y_ = [tuple(F(i == j) for j in range(4)) for i in range(4)]
for c in (F(1), F(2, 7), F(5)):
    fx, fy = lin((1 / (2 * c), lx), (F(-1, 2), X)), lin((1 / (2 * c), ly), (F(-1, 2), Y_))
    A = lin((1, fx), (1, Y_), (-1, fy))
    # log(g(t)/t) = -c t, so log(g(A)/A * g(x) y/g(y)) = -c A + log x - c x + c y
    value = lin((-c, A), (1, lx), (-c, X), (c, Y_))
    need(value == lin((F(1, 2), lx), (F(1, 2), ly), (-c / 2, X), (-c / 2, Y_)), "the example is not symmetric")
print("1. example and family (b): g(A)G/A = sqrt(g(x)g(y)) for c = 1, 2/7, 5: exact identity")


def exp_bounds(t, terms=40):
    """Fractions below and above exp(t), 0 <= t <= 1."""
    s, term = F(0), F(1)
    for n in range(terms):
        s += term
        term = term * t / (n + 1)
    return s, s + 2 * term


x, y = F(2, 5), F(4, 5)
am, hm = (x + y) / 2, 2 * x * y / (x + y)
need((am, hm) == (F(3, 5), F(8, 15)), "means of 0.4 and 0.8")
# (h e^-h)^2 against x y e^-(x+y): the ratio is (x y/am^2) e^(2(am - hm)) = (8/9) e^(2/15)
need(x * y / am**2 == F(8, 9) and 2 * (am - hm) == F(2, 15), "ratio for 0.4 and 0.8")
need(1 + F(2, 15) > F(9, 8) and exp_bounds(F(2, 15))[0] > 1 + F(2, 15), "the mean is not H")


def below(m):
    """Is m e^-m < sqrt(xy) e^-(x+y)/2 ?  Squared: m^2 e^(x+y-2m) < x y. Exact answer or an error."""
    lo, hi = exp_bounds(x + y - 2 * m)
    need(m * m * hi < x * y or m * m * lo > x * y, "bounds too weak")
    return m * m * hi < x * y


need(below(F(52460, 100000)) and not below(F(52461, 100000)), "enclosure of the mean of 0.4 and 0.8")
print("   mean of 0.4 and 0.8: between 0.52460 and 0.52461; harmonic mean 8/15 = 0.53333...")

# ---------- 2. the linear system (2) and its solution (3); the four cases of Step 4 ----------
count = 0
for _ in range(400):
    qx, qy, px, py = [F(random.randint(-30, 30), 31) for _ in range(4)]
    if qx + qy == 0:
        continue
    pa = (qx * (1 + qy) * px + qy * (1 - qx) * py) / (qx + qy)
    pb = (qx * (1 - qy) * px + qy * (1 + qx) * py) / (qx + qy)
    need(pa * (1 + qx) - pb * (1 - qx) == 2 * px * qx, "first equation of (2)")
    need(pa * (1 - qy) - pb * (1 + qy) == -2 * py * qy, "second equation of (2)")
    if qx * qy > 0:
        need(min(px, py) <= min(pa, pb) and max(pa, pb) <= max(px, py), "convex combinations")
    count += 1
L, M, u, v = var("L"), var("M"), var("u"), var("v")  # u = P(L), v = P(M)
first = lambda a, b: a * (1 + L) - b * (1 - L) - 2 * u * L
second = lambda a, b: a * (1 - M) - b * (1 + M) + 2 * v * M
need((second(u, u) + 2 * M * (u - v)).zero(), "case both right")
need((first(v, v) + 2 * L * (u - v)).zero(), "case both left")
need((first(u, v) - (1 - L) * (u - v)).zero() and (second(u, v) - (1 - M) * (u - v)).zero(), "case right, left")
need((first(v, u) + (1 + L) * (u - v)).zero() and (second(v, u) + (1 + M) * (u - v)).zero(), "case left, right")
print("2. system (2), solution (3): %d random exact tests; four cases of Step 4: exact identities" % count)

# ---------- 3. the expansion of (1): equations (5) and (6) ----------
h = var("h")
p_ = [var("p%d" % i) for i in range(5)]
q_ = [var("q%d" % i) for i in range(5)]


def cut(a):
    return P({k: c for k, c in a.t.items() if dict(k).get("h", 0) <= 5})


def dx(a):
    """d/dx of a polynomial in p0..p3, q0..q3."""
    r = P()
    for i in range(4):
        r = r + a.d("p%d" % i) * p_[i + 1] + a.d("q%d" % i) * q_[i + 1]
    return r


w1 = -(p_[0] * q_[0])  # w' = -pq
w3 = dx(dx(w1))
w5 = dx(dx(w3))
K = q_[0] * h + q_[2] * h**3 * F(1, 6) + q_[4] * h**5 * F(1, 120)
K3 = cut(cut(K * K) * K)
K5 = cut(cut(K3 * K) * K)
diff = p_[0] * K + p_[2] * K3 * F(1, 6) + p_[4] * K5 * F(1, 120)
diff = diff + w1 * h + w3 * h**3 * F(1, 6) + w5 * h**5 * F(1, 120)
eq5 = p_[2] * (q_[0] ** 3 - q_[0]) - 2 * p_[1] * q_[1]
eq6 = p_[4] * (q_[0] ** 5 - q_[0]) + 10 * p_[2] * q_[0] ** 2 * q_[2]
eq6 = eq6 - 4 * p_[3] * q_[1] - 6 * p_[2] * q_[2] - 4 * p_[1] * q_[3]
need(diff.coeff("h", 1).zero(), "order 1")
need((6 * diff.coeff("h", 3) - eq5).zero(), "equation (5)")
need((120 * diff.coeff("h", 5) - eq6).zero(), "equation (6)")
print("3. expansion of (1) to order 5: equations (5) and (6) confirmed")

# ---------- 4. from (6) to (7) ----------
r0 = var("q0", -2) - 1  # p' = C r0
r1 = dx(r0)
r2 = dx(r1)
r3 = dx(r2)
q0, q1, q2, q3 = q_[:4]
need((r1 * (q0**3 - q0) - 2 * r0 * q1).zero(), "p' = C(1-q^2)/q^2 solves (5)")
six = r3 * (q0**5 - q0) + 10 * r1 * q0**2 * q2 - 4 * r2 * q1 - 6 * r1 * q2 - 4 * r0 * q3
seven = (1 - q0**2) ** 2 * q0 * q3 + (1 - q0**2) * (9 * q0**2 - 1) * q1 * q2 + 12 * q0**3 * q1**3
need((six * q0**3 + 2 * seven).zero(), "equation (7)")
print("4. equation (7) for q alone: confirmed")

# ---------- 5. the solution of (7) by hand ----------
s = var("s")
for n in (2, 3):  # Z = (1-s)^n
    Z = (1 - s) ** n
    Z1 = Z.d("s")
    need(((s - 1) ** 2 * Z1.d("s") - 4 * (s - 1) * Z1 + 6 * Z).zero(), "Euler equation")
    z = (1 - q**2) ** n
    z1 = z.d("q")
    lin7 = (1 - q**2) ** 2 * q * z1.d("q") + (1 - q**2) * (9 * q**2 - 1) * z1 + 24 * q**3 * z
    need(lin7.zero(), "linear equation for z(q)")
A_, B_, R, a, D_, C_, sg = [var(n) for n in ("A", "B", "R", "a", "D", "C", "sg")]


def reduce(e):
    """Use R^2 = A + B q^2 and sg^2 = 1."""
    out = P()
    for k, c in e.t.items():
        ex = dict(k)
        n, m = ex.pop("R", 0), ex.pop("sg", 0)
        t = P({tuple(sorted(ex.items())): c}) * (A_ + B_ * q**2) ** (n // 2)
        out = out + (t * R if n % 2 else t) * (sg if m % 2 else 1)
    return out


# Case AB != 0: p = aR/q + D, q' = sg(1-q^2)R, C = -sg a A. The condition (8), multiplied by q^2:
pq = a * R + D_ * q  # p q
Csub = -(sg * a * A_)
E = reduce(pq**2 * (q + 2) ** 2 - Csub * (1 - q**2) * (q + 2) - sg * q * (1 - q**2) * R * pq)
ER, E0 = E.coeff("R", 1), E.coeff("R", 0)
need((ER - (2 * a * D_ * q * (q + 2) ** 2 - sg * D_ * q**2 * (1 - q**2))).zero(), "part with R")
need((ER.at(q=1) - 18 * a * D_).zero(), "D = 0")
E0 = E0.at(D=0)
need((E0.at(q=1) - 9 * a**2 * (A_ + B_)).zero(), "q = 1")
need((E0.at(q=-2) - (-6) * sg * a * (A_ + 4 * B_)).zero(), "q = -2")
# p' computed in two ways: p' = p_q q' = C(1-q^2)/q^2 with R_q = Bq/R (multiplied by q^2 R)
dp = a * B_ * q**2 - a * (A_ + B_ * q**2)
need((dp + a * A_).zero(), "derivative of p with respect to q")
# Case B = 0: p = e/q + D, q' = b(1-q^2).  Case A = 0: p = e/q^2 + D, q' = b q (1-q^2).
e, b = var("e"), var("b")
E1 = (e + D_ * q) ** 2 * (q + 2) ** 2 - C_ * (1 - q**2) * (q + 2) - b * q * (1 - q**2) * (e + D_ * q)
need((E1.at(q=1) - 9 * (e + D_) ** 2).zero() and (E1.at(q=-1) - (e - D_) ** 2).zero(), "case B = 0")
E2 = (e + D_ * q**2) ** 2 * (q + 2) ** 2 - C_ * q**2 * (1 - q**2) * (q + 2) - b * q**3 * (1 - q**2) * (e + D_ * q**2)
need((E2.at(q=0) - 4 * e**2).zero(), "case A = 0")
print("5. solution q'^2 = (1-q^2)^2 (A+Bq^2) and the three final cases: exact identities")

# ---------- 6. second way: elimination, independent of part 5 ----------
# T = x d/dx, Y = C x^2 (q+2)(q^2-1)/q^2, Tq = -(q+2)(1+Y), N TY = Y(2N - (1+Y)(N + 2(q+2))), N = q(q^2-1)
Y = var("Y")
N = q * (q**2 - 1)
Tq = -(q + 2) * (1 + Y)
NTY = Y * (2 * N - (1 + Y) * (N + 2 * (q + 2)))
# TY from the definition of Y: TY/Y = 2 + Tq (1/(q+2) + 2q/(q^2-1) - 2/q)
need((NTY * (q + 2) - Y * (2 * N * (q + 2) + Tq * (N + 2 * q**2 * (q + 2) - 2 * (q**2 - 1) * (q + 2)))).zero(), "TY")
NT = lambda G: G.d("q") * Tq * N + G.d("Y") * NTY  # N times T
D2 = NT(Tq)  # T^2 q = D2/N
D3 = NT(D2) - D2 * N.d("q") * Tq  # T^3 q = D3/N^2
X1, X2, X3 = Tq, D2 - Tq * N, D3 - 3 * D2 * N + 2 * Tq * N**2  # x q', x^2 q'' N, x^3 q''' N^2
G = (1 - q**2) ** 2 * q * X3 + (1 - q**2) * (9 * q**2 - 1) * X1 * X2 * N + 12 * q**3 * X1**3 * N**2
cubic = 6 * (q**2 - 1) ** 2 * (q + 4) * Y**3
cubic = cubic + (3 * q**6 + 36 * q**5 + 73 * q**4 - 34 * q**3 - 96 * q**2 + 14 * q + 40) * Y**2
cubic = cubic + (3 * q**6 + 36 * q**5 + 79 * q**4 + 2 * q**3 - 48 * q**2 + 2 * q + 16) * Y
cubic = cubic + 2 * q * (3 * q**4 + 14 * q**3 + 10 * q**2 + q - 1)
need((G * q + 2 * (q + 2) * cubic * N**2).zero(), "the cubic")
quartic = NT(cubic)


def coeffs(e, n):
    return [e.coeff("Y", i).number() for i in range(n, -1, -1)]


def det(m):
    m, r = [row[:] for row in m], F(1)
    for i in range(len(m)):
        k = next((k for k in range(i, len(m)) if m[k][i] != 0), None)
        if k is None:
            return F(0)
        if k != i:
            m[i], m[k], r = m[k], m[i], -r
        r *= m[i][i]
        for k in range(i + 1, len(m)):
            t = m[k][i] / m[i][i]
            m[k] = [a - t * b for a, b in zip(m[k], m[i])]
    return r


c3, c4 = coeffs(cubic.at(q=2), 3), coeffs(quartic.at(q=2), 4)
need(c3 == [324, 1924, 2452, 804], "cubic at q = 2")
sylvester = [[F(0)] * i + c3 + [F(0)] * (3 - i) for i in range(4)]
sylvester += [[F(0)] * i + c4 + [F(0)] * (2 - i) for i in range(3)]
res = det(sylvester)
need(res != 0 and res.denominator == 1, "the resultant vanishes at q = 2")
print("6. second way: the cubic is confirmed; resultant at q = 2 is", res)

# ---------- 7. the ends of the interval in family (b) ----------
for t in (F(1, 3), F(1)):  # t = c x; q = -2 + 1/t must run from 1 to -1
    need(abs(-2 + 1 / t) == 1, "ends of the interval")
for i in range(1, 400):
    t = F(i, 200)
    f1, m1, g1 = (1 / t - 1) / 2, (3 - 1 / t) / 2, 1 / t - 1  # f', (id-f)', (log g)'/c
    need((f1 > 0 and m1 > 0 and g1 > 0) == (F(1, 3) < t < 1), "monotone exactly on (1/3, 1)")
print("7. family (b): f, id-f, g, id/g increase exactly for 1/3 < cx < 1 (399 exact tests)")

# ---------- 8. numerical test of equation (1) ----------


def defect(f, logg, x, y):
    a, b = f(x) + y - f(y), f(y) + x - f(x)
    left = logg(a) - a.ln() + logg(x) + y.ln() - logg(y)
    right = logg(b) - b.ln() + logg(y) + x.ln() - logg(x)
    return abs(left - right)


tiny = D(10) ** -45
pairs = [(D(random.randint(3400, 9999)) / 10000, D(random.randint(3400, 9999)) / 10000) for _ in range(300)]
pairs = [(x, y) for x, y in pairs if abs(x - y) > D("0.01")]
half = D(1) / 2
worst = max(defect(lambda t: (t.ln() - t) / 2, lambda t: t.ln() - t, x, y) for x, y in pairs)
need(worst < tiny, "the example fails numerically")
worst = max(defect(lambda t: t / 2, lambda t: t.ln() / 2, x, y) for x, y in pairs)
need(worst < tiny, "the classical case fails numerically")
# other functions with the first order relation f' = xg'/(2(g-xg')): not symmetric
least = min(defect(lambda t: 3 * t / 4, lambda t: t.ln() * 3 / 5, x, y) for x, y in pairs)
need(least > D(10) ** -9, "f = 3x/4, g = x^(3/5) should not be symmetric")
print("8. %d random pairs, 50 digits: example and classical case symmetric, f = 3x/4 with g = x^(3/5) not" % len(pairs))
print("ALL CHECKS PASS")
