"""Checks for PROOF.md: projective factorization over the complete directed graph.
A law is a dictionary from points (tuples) to weights. Exact fractions decide every test in sections 1, 2, 3 and 5.
In section 4 a program with 60 digits finds the factors; their marginals agree exactly, and the error of the product
is then computed with exact fractions. Standard Python, no packages."""
from decimal import Decimal, getcontext
from fractions import Fraction as F
from itertools import product
from math import exp, log, prod
from random import Random

getcontext().prec = 60


def points(sizes):
    return list(product(*map(range, sizes)))


def marginal(Q, v):
    """The marginal of Q on all coordinates except v."""
    R = {}
    for x, q in Q.items():
        y = x[:v] + x[v + 1:]
        R[y] = R.get(y, 0) + q
    return R


def factors(Qs, sizes):
    """The product of the factors as a dictionary, or None if the conditions of the definition fail."""
    n = len(sizes)
    X = points(sizes)
    Qs = [{x: F(Q.get(x, 0)) for x in X} for Q in Qs]
    if len(Qs) != n or any(min(Q.values()) < 0 or sum(Q.values()) != 1 for Q in Qs):
        return None
    R = [marginal(Q, v) for v, Q in enumerate(Qs)]
    if any(marginal(Q, v) != R[v] for Q in Qs for v in range(n)):
        return None
    out = {}
    for x in X:
        d = [R[v][x[:v] + x[v + 1:]] for v in range(n)]
        out[x] = prod(Q[x] / r for Q, r in zip(Qs, d)) if min(d) > 0 else F(0)
    return out


def error(P, Qs, sizes):
    """Largest difference between P and the product of the factors; None if the factors are not allowed."""
    out = factors(Qs, sizes)
    return None if out is None else max(abs(out[x] - P.get(x, 0)) for x in out)


def scale(Q):
    m = sum(Q.values())
    return {x: q / m for x, q in Q.items()}


# 1. the worked example, and the example with an impossible value
B3 = (2, 2, 2)
one, two, odd = [(1, 0, 0), (0, 1, 0), (0, 0, 1)], [(0, 1, 1), (1, 0, 1), (1, 1, 0)], [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]


def triple(w, r):
    """Factors for P(000) = w, P(111) = 1 - w = r^2."""
    a, b = w / (1 - w), 1 / (1 - r)
    Q1 = {(0, 0, 0): a, (1, 1, 1): b, **{x: F(1) for x in one}}
    Q2 = {(0, 0, 0): a + 1, (1, 1, 1): b - 1, **{x: F(1) for x in two}}
    return [scale(Q1), scale(Q2), scale(Q2)]


def copy(s, r):
    """Factors for P(000) = s^2, P(110) = 1 - s^2 = r^2: the first two are equal, the third is always 0."""
    a, b = 1 / (1 - s), 1 / (1 - r)
    Q1 = {(0, 0, 0): a, (1, 1, 0): b, (1, 0, 1): F(1), (0, 1, 1): F(1)}
    Q2 = {(0, 0, 0): a - 1, (1, 1, 0): b - 1, **{x: F(1) for x in odd}}
    return [scale(Q1), scale(Q2), scale(Q2)]


E1 = {(0, 0, 0): F(3, 4), (1, 1, 1): F(1, 4)}
E2 = {(0, 0, 0): F(9, 25), (1, 1, 0): F(16, 25)}
Q1 = {(0, 0, 0): F(3, 8), (1, 1, 1): F(2, 8), **{x: F(1, 8) for x in one}}
Q2 = {(0, 0, 0): F(4, 8), (1, 1, 1): F(1, 8), **{x: F(1, 8) for x in two}}
C1 = {(0, 0, 0): F(5, 19), (1, 1, 0): F(10, 19), (1, 0, 1): F(2, 19), (0, 1, 1): F(2, 19)}
C2 = {(0, 0, 0): F(3, 19), (1, 1, 0): F(8, 19), **{x: F(2, 19) for x in odd}}
assert error(E1, [Q1, Q2, Q2], B3) == 0 and [Q1, Q2, Q2] == triple(F(3, 4), F(1, 2))
assert error(E2, [C1, C2, C2], B3) == 0 and [C1, C2, C2] == copy(F(3, 5), F(4, 5))
assert all(error(E1, Qs, B3) == 0 for Qs in ([Q2, Q1, Q2], [Q2, Q2, Q1]))
print("1. both examples of the README hold exactly, with factors in eighths and in nineteenths")

# 2. the closed forms
for k in range(1, 200):
    r = F(k, 200)
    assert error({(0, 0, 0): 1 - r * r, (1, 1, 1): r * r}, triple(1 - r * r, r), B3) == 0
pyth = {(F(p * p - q * q, p * p + q * q), F(2 * p * q, p * p + q * q)) for p in range(2, 16) for q in range(1, p)}
for s, r in pyth:
    assert error({(0, 0, 0): s * s, (1, 1, 0): r * r}, copy(s, r), B3) == 0
print(f"2. the closed forms hold exactly for 199 and {len(pyth)} laws")

# 3. a state space with one point: all factors are the same law Q, and the product is never the law of two equal bits
SMALL = (2, 2, 1)
D = {(0, 0, 0): F(1, 2), (1, 1, 0): F(1, 2)}
best, total = F(1), 0
for i, j, k in product(range(25), repeat=3):
    if i + j + k <= 24:
        Q = dict(zip(points(SMALL), (F(i, 24), F(j, 24), F(k, 24), F(24 - i - j - k, 24))))
        best, total = min(best, error(D, [Q] * 3, SMALL)), total + 1
assert best > F(1, 20) and error(D, copy(F(3, 5), F(4, 5)), B3) > 0
print(f"3. third space with one point: {total} laws Q tried, the product misses the law of two equal fair bits by at least {float(best):.3f}")


# 4. the method of the proof: minimise the convex function F(N)
def solve(P, sizes):
    """Q_1 = N + h^-, Q_2 = ... = Q_n = N + h^+. First one coordinate after the other, then Newton steps."""
    n, X, S = len(sizes), points(sizes), sorted(x for x in P if P[x])
    h = {x: prod(1 if c < k - 1 else 1 - k for c, k in zip(x, sizes)) for x in X}
    lines = {x: [[x[:v] + (c,) + x[v + 1:] for c in range(k)] for v, k in enumerate(sizes)] for x in S}
    N = {x: 1.0 if x in S else 0.0 for x in X}
    up, down = {x: max(z, 0) for x, z in h.items()}, {x: max(-z, 0) for x, z in h.items()}
    for sweep in range(400):
        worst = 0
        for x in S:
            rest = [sum(N[y] + down[y] for y in line) - N[x] for line in lines[x]]

            def slope(z):
                return log(z + down[x]) + (n - 1) * log(z + up[x]) - sum(log(c + z) for c in rest) - log(P[x])
            lo, hi = -60.0, 60.0
            for _ in range(60):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if slope(exp(mid)) < 0 else (lo, mid)
            worst, N[x] = max(worst, abs(N[x] / exp(lo) - 1)), exp(lo)
        if worst < 1e-9:
            break
    N = {x: Decimal(z) for x, z in N.items()}
    lnP = {x: Decimal(P[x].numerator).ln() - Decimal(P[x].denominator).ln() for x in S}
    for step in range(60):
        R = {x: [sum(N[y] + down[y] for y in line) for line in lines[x]] for x in S}
        rows = []
        for x in S:
            a, b = N[x] + down[x], N[x] + up[x]
            row = [-sum((1 / R[x][v] for v in range(n) if y in lines[x][v]), Decimal(0)) for y in S]
            row[S.index(x)] += 1 / a + (n - 1) / b
            rows.append(row + [lnP[x] + sum(c.ln() for c in R[x]) - a.ln() - (n - 1) * b.ln()])
        for i in range(len(S)):                     # Gauss elimination; the matrix is positive definite
            for j in range(len(S)):
                if j != i:
                    t = rows[j][i] / rows[i][i]
                    rows[j] = [p - t * q for p, q in zip(rows[j], rows[i])]
        d = {x: rows[i][-1] / rows[i][i] for i, x in enumerate(S)}
        t = min([Decimal(1)] + [-N[x] / d[x] * 9 / 10 for x in S if d[x] < 0])
        for x in S:
            N[x] += t * d[x]
        if max(abs(d[x] / N[x]) for x in S) < Decimal(10) ** -50:
            break
    N = {x: F(z) for x, z in N.items()}
    first = scale({x: N[x] + down[x] for x in X})
    other = scale({x: N[x] + up[x] for x in X})
    return N, [first] + [other] * (n - 1)


def random_law(seed, sizes, atoms=None):
    rng = Random(seed)
    X = points(sizes)
    S = rng.sample(X, atoms) if atoms else X
    return scale({x: F(rng.randint(1, 30)) for x in S})


half = F(1, 2)
LAWS = [("000 and 111, one half each", B3, {(0, 0, 0): half, (1, 1, 1): half}),
        ("000 and 111, weights 999/1000 and 1/1000", B3, {(0, 0, 0): F(999, 1000), (1, 1, 1): F(1, 1000)}),
        ("two equal fair bits, third value always 0", B3, D),
        ("even number of ones", B3, {x: F(1, 4) for x in points(B3) if sum(x) % 2 == 0}),
        ("Example 3.1 of the paper, over K3", B3, {**{(i, j, 0): F(1, 8) for i in (0, 1) for j in (0, 1)}, (0, 0, 1): half}),
        ("Example 3.3 of the paper, over K3", (3, 3, 3),
         {(0, 0, 0): F(1, 8), (2, 2, 2): F(1, 8), **{x: F(1, 4) for x in one}}),
        ("random, all 8 points", B3, random_law(1, B3)),
        ("random, all 12 points of 2 x 2 x 3", (2, 2, 3), random_law(2, (2, 2, 3))),
        ("random, 7 points of 2 x 3 x 4", (2, 3, 4), random_law(3, (2, 3, 4), 7)),
        ("four quantities, 5 random points", (2, 2, 2, 2), random_law(4, (2, 2, 2, 2), 5)),
        ("two quantities, equal fair bits", (2, 2), {(0, 0): half, (1, 1): half})]
print("4. the method of the proof: factors with exactly equal marginals, and the error of the product")
found = {}
for name, sizes, P in LAWS:
    assert sum(P.values()) == 1
    N, Qs = solve(P, sizes)
    e = error(P, Qs, sizes)
    assert e is not None and e < F(1, 10 ** 45) and all(N[x] > 0 for x in P)
    assert all(min(marginal(Q, v).values()) > 0 for v, Q in enumerate(Qs))
    found[name] = N, Qs
    print(f"   {name}: error below 1e-45")
root = Decimal(2).sqrt()
N = found[LAWS[0][0]][0]
assert abs(N[0, 0, 0] - 1) < F(1, 10 ** 45) and abs(N[1, 1, 1] - F(1 + root)) < F(1, 10 ** 45)
print("   the first one agrees with the closed form")

# 5. planted errors must be caught
swapped = {**Q1, (0, 0, 0): Q1[1, 1, 1], (1, 1, 1): Q1[0, 0, 0]}
moved = {**Q2, (0, 1, 1): F(0), (1, 0, 0): F(1, 8)}
name, sizes, P = LAWS[5]
N, Qs = found[name]
tiny = F(1, 10 ** 30)
one_changed = [{**Qs[0], (0, 0, 0): Qs[0][0, 0, 0] + tiny, (2, 2, 2): Qs[0][2, 2, 2] - tiny}] + Qs[1:]
all_changed = [{**Q, (0, 0, 0): Q[0, 0, 0] + tiny, (2, 2, 2): Q[2, 2, 2] - tiny} for Q in Qs]
caught = [error(E1, [swapped, Q2, Q2], B3) is None,                             # two weights exchanged
          error(E1, [Q1, moved, Q2], B3) is None,                           # one weight moved
          error(E1, [Q1, Q1, Q2], B3) > 0,                                  # allowed factors, wrong product
          error(E1, [Q1, Q1, Q1], B3) > 0,
          error({(0, 0, 0): F(1, 4), (1, 1, 1): F(3, 4)}, [Q1, Q2, Q2], B3) > 0,    # law reflected
          error(E1, triple(F(3, 4), F(-1, 2)), B3) is None,                  # wrong sign of the root
          error(E2, copy(F(4, 5), F(3, 5)), B3) > 0,                        # weights exchanged
          error(P, one_changed, sizes) is None,                             # a change in the 30th digit
          error(P, all_changed, sizes) > F(1, 10 ** 45),
          error(E2, [E2, E2, E2], B3) > 0]                                  # the law itself as factor
assert all(caught), caught
print(f"5. {len(caught)} planted errors are caught")
print("ALL TESTS PASS")
