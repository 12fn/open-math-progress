"""Sanity tests for the paper; equation and lemma numbers are those of paper.pdf. They start from the definitions of mean, spread and quotient. They are tests, not proofs:
the steps of the proof that concern singular laws cannot be tested by a computation with finitely many numbers.
Standard library only, fixed random seeds. The output has no floating-point digits, so it is the same on all machines."""
import sys
from fractions import Fraction as Fr
from itertools import product
from math import comb, cos, erf, exp, gamma, log, pi, sqrt
from random import Random

BAD = 0


def ok(text, cond):
    global BAD
    BAD += not cond
    print(("ok   " if cond else "FAIL ") + text, flush=True)


def planted(text, noticed):
    ok("planted: " + text + (": noticed" if noticed else ": NOT NOTICED"), noticed)


# ---------------------------------------------------------------- spreads U(l), l sorted with sum 0
def rng_(l): return l[-1] - l[0]
def gini(l): return sum((2 * i - len(l) + 1) * x for i, x in enumerate(l)) * 2 / (len(l) * (len(l) - 1))
def lopsided(l): return l[-1] - l[0] + 5 * (l[1] - l[0])
def deviation(l): return sqrt(sum(x * x for x in l))
def jumpy(l): return (l[-1] - l[0]) * (2 if l[-1] > -l[0] * (1 + 1e-9) else 1)          # not continuous


SPREADS = {"range": rng_, "Gini": gini, "range + 5(X_(2) - X_(1))": lopsided, "deviation": deviation, "a discontinuous U": jumpy}


def stat(xs, U):
    m = sum(xs) / len(xs)
    return m, U(sorted(x - m for x in xs))


# ---------------------------------------------------------------- 0. the two-sided bound (1)
R = Random(1)
bounds = {"range": lambda n: (1, 1), "Gini": lambda n: (2 / n, 1), "range + 5(X_(2) - X_(1))": lambda n: (1, 6),
          "deviation": lambda n: (.5, n), "a discontinuous U": lambda n: (1, 2)}
good = True
for _ in range(20000):
    n = R.randint(2, 6)
    xs = [R.expovariate(1) for _ in range(n)]
    r = max(xs) - min(xs)
    for name, U in SPREADS.items():
        z = stat(xs, U)[1]
        c, C = bounds[name](n)
        good &= c * r * (1 - 1e-9) <= z <= C * r * (1 + 1e-9) and abs(stat([3 * x for x in xs], U)[1] - 3 * z) < 1e-9 * (1 + z)
ok("c R <= Z <= C R and homogeneity for the five spreads used below, 20000 samples", good)

# ---------------------------------------------------------------- 1. the example: two exponential waiting times
# V = 2|X1-X2|/(X1+X2) should be uniform on (0,2) and independent of M. Joint distribution function by integration:
# P(M <= m, V <= q) = integral over s = X1+X2 <= 2m of e^-s * length{x : |2x-s| <= qs/2}.
good = True
for m in (.3, 1., 2.5):
    for q in (.2, 1., 1.7):
        N = 4000
        num = 0
        for i in range(N):
            s = 2 * m * (i + .5) / N
            num += exp(-s) * (min(s, s / 2 + q * s / 4) - max(0, s / 2 - q * s / 4)) * 2 * m / N
        good &= abs(num - (1 - (1 + 2 * m) * exp(-2 * m)) * q / 2) < 1e-6
ok("example, n = 2, exponential law: P(M <= m, V <= q) = P(M <= m) q/2", good)
ok("waits (1,3) and (10,30): means 2 and 20, relative spread 1 both times",
   [(Fr(a + b, 2), Fr(abs(a - b) * 2, a + b)) for a, b in ((1, 3), (10, 30))] == [(2, 1), (20, 1)])
ok("uniform law on (0,1): if the mean is 0.9, the relative spread is at most 2/9",
   max(abs(2 * x - Fr(9, 5)) / Fr(9, 10) for x in (Fr(i, 500) for i in range(501)) if 0 <= Fr(9, 5) - x <= 1) == Fr(2, 9))


# ---------------------------------------------------------------- 2. independence by simulation, from the definition
def E1(r): return -log(1 - r.random())
def N01(r): return sqrt(2 * E1(r)) * cos(2 * pi * r.random())


def cantor(r):
    b = r.getrandbits(30)
    return sum(2 * ((b >> i) & 1) / 3 ** (i + 1) for i in range(30))


def chi2(law, n, U, relative, seed, N=40000, cells=5):
    """Chi-square statistic of the 5 x 5 table of ranks of mean and (relative) spread; about 16 under independence."""
    r = Random(seed)
    data = []
    for _ in range(N):
        m, z = stat([law(r) for _ in range(n)], U)
        data.append((m, z / m if relative else z))
    cut = [[sorted(d[k] for d in data)[N * i // cells] for i in range(1, cells)] for k in (0, 1)]
    t = [[0] * cells for _ in range(cells)]
    for d in data:
        t[sum(d[0] >= c for c in cut[0])][sum(d[1] >= c for c in cut[1])] += 1
    row, col = [sum(x) for x in t], [sum(x) for x in zip(*t)]
    return sum((t[i][j] - row[i] * col[j] / N) ** 2 * N / (row[i] * col[j]) for i in range(cells) for j in range(cells))


LIMIT = 50
GAMMA = {"gamma(1/2)": lambda r: N01(r) ** 2 / 2, "gamma(2)": lambda r: E1(r) + E1(r)}
CASES = [(2, "range"), (3, "range + 5(X_(2) - X_(1))"), (4, "Gini"), (3, "a discontinuous U")]
seed = 10
for title, laws, rel in (("M and Z/M, laws gamma(1/2) and gamma(2)", GAMMA, True),
                         ("M and Z, normal law", {"normal": lambda r: 3 + N01(r)}, False)):
    vals = []
    for law in laws.values():
        for n, name in CASES:
            seed += 1
            vals.append(chi2(law, n, SPREADS[name], rel, seed))
    ok(f"{title}: no dependence seen, {len(vals)} tables of 40000 samples", max(vals) < LIMIT)
WRONG = [("uniform law, M and Z/M", lambda r: r.random(), True), ("lognormal law, M and Z/M", lambda r: exp(N01(r)), True),
         ("Cantor law (singular), M and Z/M", cantor, True), ("normal law with mean 3, M and Z/M instead of M and Z", lambda r: 3 + N01(r), True),
         ("Laplace law, M and Z", lambda r: E1(r) - E1(r), False), ("Cantor law (singular), M and Z", cantor, False),
         ("exponential law, M and Z instead of M and Z/M", E1, False)]
for text, law, rel in WRONG:
    vals = []
    for n, name in CASES[:3]:
        seed += 1
        vals.append(chi2(law, n, SPREADS[name], rel, seed))
    planted(text, min(vals) > 2 * LIMIT)

# ---------------------------------------------------------------- 3. no atoms: exact arithmetic with finite laws
r = Random(3)
good = found = True
for _ in range(60):
    n = r.choice((2, 3))
    k = r.randint(2, 4)
    xs = r.sample(range(1, 12), k)
    w = [r.randint(1, 5) for _ in xs]
    F = {x: Fr(a, sum(w)) for x, a in zip(xs, w)}
    G, kappa = {}, Fr(0)
    for t in product(F, repeat=n):
        p = Fr(1)
        for x in t:
            p *= F[x]
        G[Fr(sum(t), n)] = G.get(Fr(sum(t), n), 0) + p
        if max(t) == min(t):
            kappa += p
    good &= kappa == sum(p ** n for p in F.values())
    found &= any(F.get(y, 0) ** n != kappa * p for y, p in G.items())
ok("60 random laws with 2 to 4 atoms: P(R = 0) = sum of p^n, and {R = 0} is never independent of M (exact)", good and found)

# ---------------------------------------------------------------- 4. the counting step in the doubling lemma, any law
r = Random(4)
good, small = True, False
for _ in range(150):
    n = r.choice((2, 3))
    xs = [r.randint(0, 60) for _ in range(6)] if r.random() < .5 else [sum(2 * r.randint(0, 1) * 3 ** i for i in range(4)) for _ in range(6)]
    a, b, d, k = 10, 40, r.choice((2, 3, 5)), r.choice((1, 2, 3))
    left = Fr(sum(1 for t in product(xs, repeat=n) if a * n <= sum(t) <= b * n and max(t) - min(t) <= k * d), len(xs) ** n)
    cells = [j for j in range(-20, 80) if j * d <= b and (j + 1) * d > a]
    near = {j + i for j in cells for i in range(-k, k + 1)}
    right = sum(Fr(sum(j * d <= x < (j + 1) * d for x in xs), len(xs)) ** n for j in near)
    good &= left <= (2 * k + 1) ** n * right
    small |= left > right
ok("P(M in J_0, R <= kd) <= (2k+1)^n sum of F(cell)^n: 150 finite laws, half of them on Cantor points (exact)", good)
planted("the factor (2k+1)^n left out", small)


# ---------------------------------------------------------------- 5. local inequalities for closed forms, n = 2, range
def tests(Fcdf, Gcdf, nu, theta, J, rel):
    up = low = True
    a, b = J
    for d in (.4, .1, .01, .001):
        for i in range(21):
            y = a + d + (b - a - 2 * d) * i / 20                       # I = [y-d, y+d] inside J
            Fi, Gi = Fcdf(y + d) - Fcdf(y - d), Gcdf(y + d) - Gcdf(y - d)
            cJ, CJ = 1 / theta(b), 1 / theta(a)
            up &= Fi ** 2 <= nu(CJ * 2 * d) * Gi * (1 + 1e-9)
            low &= nu(cJ * d) * Gi <= (Fcdf(y + 2 * d) - Fcdf(y - 2 * d)) ** 2 * (1 + 1e-9)
    return up and low


ok("inequalities (5) and (6): exponential law on J = [1,2], nu(q) = q/2",
   tests(lambda x: 1 - exp(-x), lambda x: 1 - (1 + 2 * x) * exp(-2 * x), lambda q: min(1, q / 2), lambda m: m, (1, 2), True))
Phi = lambda x: (1 + erf(x / sqrt(2))) / 2
ok("inequalities (5) and (6): normal law on J = [-1,2], nu(q) = erf(q/2)",
   tests(Phi, lambda x: Phi(x * sqrt(2)), lambda q: erf(q / 2), lambda m: 1, (-1, 2), False))
tri = lambda x: 2 * x * x if x < .5 else 1 - 2 * (1 - x) ** 2
planted("(5) for the uniform law, where M and V are dependent, at the end point 1",
        any(d ** 2 > (2 * (2 * d) / 2) * (1 - tri(1 - d)) for d in (.1, .01)))


# ---------------------------------------------------------------- 6. final equations, quadrature over D_q in H
def points(n, U, q, steps):
    """Midpoints of a grid in H (coordinates w_1..w_(n-1)) with U(w) <= q, and the cell volume in H."""
    h = 2 * q / steps
    pts = []
    for t in product(range(steps), repeat=n - 1):
        w = [-q + (i + .5) * h for i in t]
        w.append(-sum(w))
        if U(sorted(w)) <= q:
            pts.append(w)
    return pts, sqrt(n) * h ** (n - 1)


def final(f, rel, pts, ms):
    """Relative variation over m of (mean over D_q of prod f(m + theta w_i)) / f(m)^n."""
    vals = []
    for m in ms:
        th, tot = m if rel else 1, 0
        for w in pts:
            p = 1
            for x in w:
                p *= f(m + th * x)
            tot += p
        vals.append(tot / f(m) ** len(pts[0]))
    return (max(vals) - min(vals)) / min(vals)


g_ = lambda a, b=1: (lambda x: x ** (a - 1) * exp(-b * x) if x > 0 else 0)
gauss = lambda x: exp(-x * x / 2 + x / 3)
D = [points(2, rng_, .4, 400)[0], points(3, lopsided, .4, 40)[0], points(4, gini, .4, 16)[0]]
msG, msN = (.3, 1., 2.7, 6.), (-2., 0., .7, 3.)
ok("equation (14), gamma laws, shapes 0.4, 1, 3.5: constant in m (n = 2, 3, 4)",
   all(final(g_(a, b), True, P, msG) < 1e-9 for P in D for a, b in ((.4, 1), (1, 2), (3.5, 1))))
ok("equation (14), normal law: constant in m (n = 2, 3, 4)", all(final(gauss, False, P, msN) < 1e-9 for P in D))
for text, f, rel in (("lognormal density", lambda x: exp(-log(x) ** 2 / 2) / x, True),
                     ("x^2 e^-x (1 + 0.1 cos(6 log x))", lambda x: x * x * exp(-x) * (1 + .1 * cos(6 * log(x))), True),
                     ("normal density in the gamma equation", gauss, True),
                     ("logistic density in the normal equation", lambda x: exp(-x) / (1 + exp(-x)) ** 2, False),
                     ("gamma density in the normal equation", lambda x: g_(3)(x + 3), False)):
    planted("equation (14), " + text, all(final(f, rel, P, msG if rel else msN) > 1e-3 for P in D))

# ---------------------------------------------------------------- 7. density identity (12) with the constant L
good, wrong = True, True
for n in (2, 3, 4):
    for a in (.6, 1, 2.5):
        f = lambda x: g_(a)(x) / gamma(a)
        g = lambda x: n * g_(n * a)(n * x) / gamma(n * a)
        v = [x ** (n - 1) * f(x) ** n / g(x) for x in msG]
        u = [f(x) ** n / g(x) for x in msG]
        good &= max(v) / min(v) - 1 < 1e-9
        wrong &= max(u) / min(u) - 1 > .1
ok("identity (12), gamma laws, n = 2, 3, 4: x^(n-1) f(x)^n / g(x) is constant", good)
planted("identity (12) without the factor x^(n-1)", wrong)
# L from the definition: n = 2, range, exponential law: nu(h)/h -> 1/2, and beta = length{v in H : |v_1 - v_2| <= 1} = sqrt 2.
ok("identity (12), exponential law, n = 2: both sides are 2x e^(-2x)",
   all(abs(.5 * 4 * x * exp(-2 * x) - sqrt(2) * sqrt(2) * x * exp(-x) ** 2) < 1e-12 for x in msG))
# n = 3, range, normal law: L from a direct integration of P(R <= h) for small h, beta by counting.
h = .02
nu = sum(3 * exp(-x * x / 2) / sqrt(2 * pi) * (Phi(x + h) - Phi(x)) ** 2 * .01 for x in (-8 + .01 * i for i in range(1601)))
P, vol = points(3, rng_, 1, 400)
beta = len(P) * vol
g0 = sqrt(3 / (2 * pi))
ok("identity (12), normal law, n = 3, range: L and beta computed, difference below 1 per cent",
   abs(nu / h ** 2 * g0 / (sqrt(3) * beta * (2 * pi) ** -1.5) - 1) < .01)

# ---------------------------------------------------------------- 8. bound for the convolution, and s(w) < 0
r = Random(8)
good = viol = True
for _ in range(200):
    a, b, c = ([r.random() ** 4 for _ in range(12)] for _ in range(3))
    s = r.randint(0, 33)
    lhs = sum(a[i] * b[j] * c[s - i - j] for i in range(12) for j in range(12) if 0 <= s - i - j < 12)
    good &= lhs <= (1 + 1e-12) * sum(x ** 1.5 for x in a) ** (2 / 3) * sum(x ** 1.5 for x in b) ** (2 / 3) * sum(x ** 1.5 for x in c) ** (2 / 3)
one = sum(1 for i in range(40) for j in range(40) if 0 <= 58 - i - j < 40)
ok("sum version of Lemma 8 with p = 3/2, n = 3: 200 random triples", good and one <= 40 ** 2)
planted("exponent p = 2 instead of p = 3/2", one > 40 ** 1.5)
good = True
for P in D:
    for w in P:
        sG, sN = sum(log(1 + x) for x in w), -sum(x * x for x in w)
        good &= max(sG, sN) < 0 or max(map(abs, w)) < 1e-12
    A = [sum(exp(a * sum(log(1 + x) for x in w)) for w in P) for a in (-20, -3, 0, 1, 5, 30)]
    good &= all(x > y for x, y in zip(A, A[1:]))
ok("s(w) < 0 for w not 0, and the mean of exp(a s) decreases in a", good)

print("ALL TESTS PASS" if not BAD else f"{BAD} TESTS FAILED")
sys.exit(bool(BAD))
