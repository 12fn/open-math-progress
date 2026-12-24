"""Tests for the paper. Standard library only. The proof uses the computer only for part 1 (values at two exponents)."""
import os
import random
import sys
from decimal import Decimal, getcontext
from itertools import product

here = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [here, os.path.join(here, "..")]
from constants import constant_metric, constant_p_metric, kappa, star  # noqa: E402
from interval import I, iv  # noqa: E402

rng = random.Random(20261223)
bad = []


def report(name, ok, more=""):
    print(("ok      " if ok else "FAILED  ") + name + (": " + more if more else ""), flush=True)
    if not ok:
        bad.append(name)


# ---------------------------------------------------------------- 1. every decimal of the proof, with rigorous rounding
LO, HI = "0.6173393771595737894980", "0.6173393771595737894981"
D = lambda s: I(s)                                                                     # noqa: E731
ln2 = I(2).ln()


class At:
    """All quantities of the proof at an exponent p (an interval)."""

    def __init__(s, p):
        P = 2 ** p
        s.p, s.P = p, P
        s.kappa = 2 * P / (4 + P * ((2 - (2 - P) ** (1 / p)) ** p - 2))
        phi = -(2 - P).ln() / p
        s.lnR = ln2 + phi
        s.R = s.lnR.exp()
        s.dphi = (P * ln2 / (2 - P) - phi) / p                                         # phi'
        s.alpha = s.R ** (1 - p)
        s.m = p * (1 + s.alpha) - 1
        s.L = (1 + s.alpha) * ((1 - p) * s.alpha - p)
        s.E = (I(4) / 3) ** (p - 1) * (1 + 1 / (3 * (1 + s.alpha)))                    # E(1/3)


report("kappa < 1 at p = " + LO, At(D(LO)).kappa < 1)
report("kappa > 1 at p = " + HI, At(D(HI)).kappa > 1)
s, t = At(I(LO, HI)), At(I(2) / 3)
report("kappa > 1 at p = 2/3", t.kappa > 1)
third = I(1) / 3


def decimals(v):
    """All inequalities between decimals in the proof. v: the rounded values that the paper states."""
    g = {k: D(x) for k, x in v.items()}
    return [
        ("0.6173 < p* < 0.6174", s.p > D("0.6173") and s.p < D("0.6174") and 1 - s.p < D("0.3827") and I(2) / 3 - s.p < D("0.0494")),
        # the table of values at p* and at 2/3
        ("R(p*)", s.R > g["R0"]), ("R(2/3)", t.R < g["R1"]),
        ("ln R(p*)", s.lnR > g["l0"]), ("ln R(2/3)", t.lnR < g["l1"]),
        ("phi'(p*)", s.dphi > g["d0"]), ("phi'(2/3)", t.dphi < g["d1"]),
        ("alpha(p*)", s.alpha < g["a0"]), ("alpha(2/3)", t.alpha > g["a1"]),
        ("L(p*)", s.L < g["L"]), ("m(p*)", s.m > g["m"]), ("ln E(p*)", s.E.ln() < -g["E"]),
        # case delta <= 0
        ("chord of 2 - 2^p", 3 * (2 - 2 ** (I(2) / 3)) > D("1.237")),
        ("-1/(1.237 e) > -(4/9) ln 2", 1 / (D("1.237") * I(1).exp()) < D("0.298") and D("0.308") < 4 * ln2 / 9),
        # step 1
        ("(ln alpha)' < -1.16", -g["l0"] + D("0.3827") * g["d1"] < D("-1.16")),
        ("(ln alpha)' > -1.459", -g["l1"] + g["d0"] / 3 > -g["la"]),
        ("(p alpha)' > 0", 1 - 2 * g["la"] / 3 > 0),
        ("N > 1.79", (1 + g["a1"]) * g["m"] * 2 / 3 > g["N"]),
        ("c < 1", 2 ** g["a0"] / (g["R0"] - 1) < 1),
        # step 2
        ("Den(1) > 1", 1 + g["N"] / 2 - g["L"] > 1),
        ("Den(3) > 0.638", 1 + 3 * g["N"] / 4 - 3 * g["L"] > g["Den"]),
        ("rho_1 < 1.752", I(3) ** (1 / g["a1"]) < g["rho"]),
        ("(1+1/rho_1)/4 > 0.392", (1 + 1 / g["rho"]) / 4 > g["X"]),
        ("0.392 * 6.89 > 1.39^3", g["X"] * g["R0"] > g["cub"] * g["cub"] * g["cub"]),
        ("left side > 0.347 T", g["Den"] * g["cub"] * g["X"] > g["left"]),
        ("1 + L + N(1-1/6.89) > 3.098", 1 + g["L"] + g["N"] * (1 - 1 / g["R0"]) > g["n0"]),
        ("T < 13.8", 1 + (g["R1"] - 1) * ((1 + g["rho"]) / 2) ** g["a0"] < g["T"]),
        ("(0.568 - 0.347) 13.8 < 3.098", (g["L"] - g["left"]) * g["T"] < g["n0"]),
        # step 3
        ("(ln E(1/3))' < 0.393", (I(4) / 3).ln() + g["a0"] * g["la"] / ((1 + g["a1"]) * (4 + 3 * g["a1"])) < g["e1"]),
        ("2/R", 2 / g["R0"] < D("0.291") and 2 / g["R1"] > D("0.265")),
        ("S' < 1.127", D("1.735") ** (I(2) / 3) * (D("1.735").ln() + 2 * D("0.291") * g["d1"] / (3 * D("1.709"))) < D("1.127")),
        ("(1/kappa)' < -0.309", -2 * ln2 / 2 ** (I(2) / 3) + D("1.127") / 2 < -g["k1"]),
        ("ln kappa - ln E > 0", g["E"] - (g["e1"] - g["k1"]) * D("0.0494") > 0),
    ]


VALUES = dict(R0="6.89", R1="7.547", l0="1.93", l1="2.022", d0="1.692", d1="2.009", a0="2.094", a1="1.961", L="0.568",
              m="0.909", E="0.0077", la="1.459", N="1.79", Den="0.638", rho="1.752", X="0.392", cub="1.39", left="0.347",
              n0="3.098", T="13.8", e1="0.393", k1="0.309")
lines = decimals(VALUES)
report(f"{len(lines)} inequalities between decimals", all(ok for _, ok in lines), ", ".join(n for n, ok in lines if not ok))
# planted errors: every stated value is moved by a few units of its last digit to the wrong side
wrong = dict(R0="6.90", R1="7.546", l0="1.931", l1="2.021", d0="1.693", d1="2.008", a0="2.093", a1="1.962", L="0.567",
             m="0.91", E="0.0078", la="1.45", N="1.80", Den="0.639", rho="1.751", X="0.393", cub="1.40", left="0.348",
             n0="3.099", T="13.7", e1="0.392", k1="0.311")
missed = [k for k in VALUES if all(ok for _, ok in decimals({**VALUES, k: wrong[k]}))]
report(f"planted: {len(wrong)} values moved to the wrong side are caught", not missed, " ".join(missed))

# ---------------------------------------------------------------- 2. the explicit lengths, 40 digits, random points
getcontext().prec = 40
ONE, TWO = Decimal(1), Decimal(2)


def data(p):
    P = TWO ** p
    R_ = 2 * (2 - P) ** (-1 / p)
    return R_, R_ ** p / (1 + TWO ** (p - 1) * (R_ - 1) ** p), R_ ** (1 - p)


def excess(p, a, k=None, al=None):
    """The largest of A, B, C minus kappa M, divided by M, at the lengths of Proposition 7."""
    R_, k0, al0 = data(p)
    k, al, b = k or k0, al or al0, 1 - a
    c = TWO ** al / (R_ - 1)
    w = (c * a ** al, c * b ** al, ONE)
    x, y = a ** p, b ** p
    M = x * w[0] ** p + y * w[1] ** p + 1
    s12, s13, s23 = (w[0] + w[1]) ** p, (w[0] + 1) ** p, (w[1] + 1) ** p
    return max(x * s13 + y * s23, x * s12 + s23, y * s12 + s13) / M - k


def exponent():
    u = rng.random()
    if u < 0.5:
        return Decimal(rng.uniform(0.6173393771595739, 0.667))
    return Decimal(rng.uniform(0.6173393771595739, 0.999)) if u < 0.9 else 1 - Decimal(10) ** Decimal(rng.uniform(-6, -2))


def mass():
    u = rng.random()
    if u < 0.4:
        return Decimal(rng.uniform(0.0001, 0.5))
    return Decimal(10) ** Decimal(rng.uniform(-12, -1)) if u < 0.7 else Decimal("0.5") - Decimal(10) ** Decimal(rng.uniform(-9, -1))


eps = Decimal("1e-30")
n = 12000
worst = max(excess(exponent(), mass()) for _ in range(n))
report(f"Proposition 7 at {n} random points (p, a)", worst < eps, "largest value of max(A,B,C)/M - kappa below 1e-30")
report("equality at a = 1/2", all(abs(excess(p, Decimal("0.5"))) < eps for p in (exponent() for _ in range(300))))
p7 = Decimal("0.7")
report("planted: kappa smaller by 1e-9 is caught", excess(p7, Decimal("0.5"), k=data(p7)[1] - Decimal("1e-9")) > eps)
report("planted: alpha changed by 1 per cent is caught",
       all(max(excess(p7, Decimal(j) / 10000, al=data(p7)[2] * f) for j in range(4900, 5100, 10)) > eps for f in (Decimal("0.99"), Decimal("1.01"))))


# ---------------------------------------------------------------- 3. the formulas and the steps of the proof
def h(r, g, p, k, al):
    v = g * r ** al
    return r ** p * ((1 + v) ** p - k * v ** p)


def Q(v, p, k, al):
    return (1 + v) ** (p - 1) * (1 + (1 + al) * v) - k * (1 + al) * v ** p


def K(v, p, k, al):
    m = p * (1 + al) - 1
    return (1 + v) ** (p - 2) * ((1 + al) * m * v * (1 + v) + (1 - p) * ((al * al - 1) * v - 1)) - k * (1 + al) * m * v ** p


e, ok = Decimal("1e-10"), True
for _ in range(300):
    p, r, g = exponent(), Decimal(rng.uniform(0.1, 4)), Decimal(rng.uniform(0.2, 3))
    k, al = Decimal(rng.uniform(1, 1.2)), Decimal(rng.uniform(1, 2.2))
    lo, mid, hi = (h(r + j * e, g, p, k, al) for j in (-1, 0, 1))
    v = g * r ** al
    ok &= abs((hi - lo) / (2 * e) - p * r ** (p - 1) * Q(v, p, k, al)) < Decimal("1e-14")
    ok &= abs((hi - 2 * mid + lo) / (e * e) - p * r ** (p - 2) * K(v, p, k, al)) < Decimal("1e-14")
report("formulas for h' and h'' against difference quotients, 300 points", ok)

ok3 = okF = okB = okQ = okd = True
PST = Decimal(LO)
for _ in range(4000):
    p = Decimal(rng.uniform(0.6173393771595739, 0.6665))
    R_, k, al = data(p)
    c = TWO ** al / (R_ - 1)
    m, de = p * (1 + al) - 1, (1 - p) * al - p
    L, N = (1 + al) * de, (1 + al) * m * (2 - p) / 2
    v = Decimal(10) ** Decimal(rng.uniform(-3, 3))
    ok3 &= K(v, p, k, al) <= (1 - p) * (1 + v) ** (p - 2) * (L * v - 1 - N * v / (1 + v))
    rho = Decimal(3) ** (1 / al) * Decimal(rng.random()) + Decimal("1e-9")
    t1, t2 = rho ** al, (1 + rho) ** al / c
    if de > 0:
        X = (1 + rho) * (1 + t2) / (rho * (1 + t1))
        okB &= X ** (2 - p) * (1 + N * t1 / (1 + t1) - L * t1) > L * t2 - 1 - N * t2 / (1 + t2)
        okQ &= Q(3 + v, p, k, al) < 0 and Q(Decimal(3), p, k, al) < 0
    okF &= rho ** (p - 2) * K(t1, p, k, al) + (1 + rho) ** (p - 2) * K(t2, p, k, al) < 0
    okd &= abs(Q(ONE, p, k, al) + TWO ** (p - 1) * Q(R_ - 1, p, k, al)) < eps
report("Lemma 8 (bound for K), 4000 points", ok3)
report("steps 2 and 3 (F concave up to rho_1, Q < 0 from 3 on), 4000 points", okB and okF and okQ)
report("F'(1) = 0", okd)

# ---------------------------------------------------------------- 4. from the definition: all spanning trees


def trees(n):
    """All spanning trees on 0..n-1 (Pruefer codes), as lists of (edge, vertices on one side)."""
    out = []
    for code in product(range(n), repeat=n - 2):
        deg = [1 + code.count(v) for v in range(n)]
        edges = []
        for v in code:
            leaf = min(u for u in range(n) if deg[u] == 1)
            edges.append((leaf, v))
            deg[leaf] -= 1
            deg[v] -= 1
        edges.append(tuple(u for u in range(n) if deg[u] == 1))
        full = []
        for x, y in edges:
            side, todo = {x}, [x]
            while todo:
                z = todo.pop()
                for f in edges:
                    if z in f and f != (x, y):
                        o = f[0] + f[1] - z
                        if o not in side:
                            side.add(o)
                            todo.append(o)
            full.append((x, y, sorted(side)))
        out.append(full)
    return out


TREES = {n: trees(n) for n in (3, 4, 5)}
report("number of trees on 3, 4, 5 points", [len(TREES[n]) for n in (3, 4, 5)] == [3, 16, 125])


def norm_p(mu, d, p):
    """The p-th power of the norm (Theorem 2.2 of the source): the cheapest spanning tree."""
    return min(sum(abs(sum(mu[z] for z in side)) ** p * d[x][y] ** p for x, y, side in T) for T in TREES[len(mu)])


def closure(d, q):
    """The largest q-metric below d: shortest paths."""
    n = len(d)
    d = [[t ** q for t in row] for row in d]
    for z in range(n):
        for x in range(n):
            for y in range(n):
                d[x][y] = min(d[x][y], d[x][z] + d[z][y])
    return [[t ** (1 / q) for t in row] for row in d]


over, top = 0, {}
for j in range(12000):
    p = rng.uniform(0.2, 0.97)
    q = 1.0 if j % 2 else p
    n = 4 if j % 6 else 5
    limit = constant_metric(p) if q == 1 else constant_p_metric(p)
    if j % 3:                                              # near the example of the source
        w3 = (2 / (2 - 2 ** p) ** (q / p) - 1) ** (1 / q)
        w = [rng.uniform(0.9, 1.1), rng.uniform(0.9, 1.1), w3 * rng.uniform(0.9, 1.1), 0.0, rng.uniform(0.1, 1)][:n]
        d = [[0 if x == y else (w[x] ** q + w[y] ** q) ** (1 / q) * (1 + 0.02 * rng.random()) for y in range(n)] for x in range(n)]
        mu = [1.0, rng.uniform(0.9, 1.1)]
    else:
        d = [[0] * n for _ in range(n)]
        for x in range(n):
            for y in range(x):
                d[x][y] = d[y][x] = 10 ** rng.uniform(-1, 1)
        mu = [rng.uniform(-1, 1), rng.uniform(-1, 1)]
    d = closure([[(d[x][y] + d[y][x]) / 2 for y in range(n)] for x in range(n)], q)
    mu.append(-sum(mu))
    ratio = (norm_p(mu, [row[:3] for row in d[:3]], p) / norm_p(mu + [0.0] * (n - 3), d, p)) ** (1 / p)
    over += ratio > limit * (1 + 1e-9)
    top[q == 1] = max(top.get(q == 1, 0), ratio / limit)
report("12000 random spaces with 4 or 5 points, all spanning trees: no ratio above the constant", over == 0,
       f"largest ratio/constant at least {min(top.values()) - 5e-4:.3f} in both classes")
ok = True
for p in (0.3, 0.5, 0.62, 0.7, 0.8, 0.9):
    for q, const in ((p, constant_p_metric(p)), (1.0, constant_metric(p))):
        if q == 1 and p < 0.6174:
            continue
        w = (1.0, 1.0, (2 / (2 - 2 ** p) ** (q / p) - 1) ** (1 / q))
        A, B, C, M = star(p, (1, 1, -2), w, q)
        d = [[0 if x == y else (w[x] ** q + w[y] ** q) ** (1 / q) for y in range(3)] + [w[x]] for x in range(3)] + [list(w) + [0]]
        full = (norm_p([1, 1, -2], [row[:3] for row in d[:3]], p) / norm_p([1, 1, -2, 0], d, p)) ** (1 / p)
        ok &= abs((min(A, B, C) / M) ** (1 / p) - const) < 1e-12 and abs(full - const) < 1e-12
report("the example of the source reaches the constant", ok)

# ---------------------------------------------------------------- 5. maximisation over all stars


def best(p, q):
    """Maximum of min(A,B,C)/M over a grid of masses and lengths, then a local search from the best grid points."""
    def value(a, u, v):
        return min((c := star(p, (a, 1 - a, -1), (2.0 ** u, 2.0 ** v, 1.0), q))[:3]) / c[3]
    pts = sorted(((value(a / 20, u / 2, v / 2), a / 20, u / 2, v / 2) for a in range(1, 11) for u in range(-18, 7) for v in range(-18, 7)),
                 reverse=True)[:6]
    w3 = (2 / (2 - 2 ** p) ** (q / p) - 1) ** (1 / q)
    from math import log2
    pts.append((0, 0.43, -log2(w3) + 0.3, -log2(w3) - 0.2))
    top = 0
    for f, a, u, v in pts:
        f, step = value(a, u, v), 0.25
        while step > 1e-7:
            for _ in range(24):
                a2 = min(0.999, max(0.001, a + step * rng.gauss(0, 0.3)))
                u2, v2 = u + step * rng.gauss(0, 1), v + step * rng.gauss(0, 1)
                f2 = value(a2, u2, v2)
                if f2 > f:
                    f, a, u, v = f2, a2, u2, v2
            step *= 0.8
        top = max(top, f)
    return top ** (1 / p)


gap, over, seen = 0, 0, {}
for q0, ps in ((0, (0.15, 0.3, 0.5, 0.7, 0.9)), (1, (0.2, 0.4, 0.55, 0.61, 0.63, 0.65, 0.7, 0.8, 0.9, 0.95))):
    for p in ps:
        const = constant_metric(p) if q0 else constant_p_metric(p)
        got = seen[q0, p] = max(1.0, best(p, 1.0 if q0 else p))
        over, gap = max(over, got / const - 1), max(gap, 1 - got / const)
report("maximisation over masses and arms, 15 pairs (p, q)", over < 1e-9 and gap < 1e-3, "never above the constant, at most 0.001 below")
report("planted: a constant smaller by 0.3 per cent is caught", seen[1, 0.8] > constant_metric(0.8) * 0.997)
P = 2 ** 0.5
report("planted: the formula without the exponent 1/p is caught", seen[0, 0.5] > 1.2 * 4 / (4 + P * (P - 2)))

# ---------------------------------------------------------------- 6. growing p, and the numbers of the introduction
ok, used = True, 0
for _ in range(60000):
    a, w = rng.random(), [10 ** rng.uniform(-1.5, 1.5) for _ in range(3)]
    p = rng.uniform(0.05, 0.98)
    p2 = rng.uniform(p, 0.99)
    one, two = star(p, (a, 1 - a, -1), w), star(p2, (a, 1 - a, -1), w)
    for i in range(3):
        if one[i] >= one[3]:
            used += 1
            ok &= two[i] > two[3] * (1 - 1e-13)
report("Lemma 5: a plan dearer than the junction stays dearer for larger p", ok and used > 10000)
A, B, C, M = star(0.8, (1, 1, -2), (1, 1, 10))
A2, B2, C2, M2 = star(0.5, (1, 1, -2), (1, 1, 10))
print(f"        example, p = 0.8: {A:.3f} {B:.3f} {C:.3f} junction {M:.3f} factor {(min(A, B, C) / M) ** 1.25:.4f}")
print(f"        example, p = 0.5: {A2:.3f} {B2:.3f} {C2:.3f} junction {M2:.3f}")
report("example of the introduction", min(A, B, C) > M and min(A2, B2, C2) < M2)
print("ALL TESTS PASS" if not bad else "TESTS FAILED: " + "; ".join(bad))
sys.exit(1 if bad else 0)
