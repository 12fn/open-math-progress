"""Checks for PROOF.md: the k-variance of a sum of two independent random variables.
Standard Python, no packages. Sections 1 to 5 use exact fractions, Section 6 uses floating-point numbers.
Run: python3 check.py
A law on the whole numbers is a dictionary {point: weight} with whole weights; the probabilities are weight / total."""
from fractions import Fraction as F
from math import erfc, exp, pi, sqrt
import random


def ok(c, what):
    if not c:
        raise SystemExit("FAILED: " + what)


def total(l):
    return sum(l.values())


def D(l, k):
    """k-variance: the best way to cut the sorted points into at most k blocks (dynamic programme)"""
    x = sorted(l)
    n = len(x)
    if n <= k:
        return F(0)
    P, M, S = [0], [0], [0]
    for t in x:
        P.append(P[-1] + l[t]); M.append(M[-1] + l[t] * t); S.append(S[-1] + l[t] * t * t)

    def cost(i, j):
        p, m = P[j] - P[i], M[j] - M[i]
        return F((S[j] - S[i]) * p - m * m, p)
    d = [F(0)] + [cost(0, j) for j in range(1, n + 1)]
    for r in range(2, k + 1):
        if r < k:
            d = [F(0)] + [min(d[i] + (cost(i, j) if i < j else 0) for i in range(j + 1)) for j in range(1, n + 1)]
        else:                                   # the last block ends at n
            return min(d[i] + (cost(i, n) if i < n else 0) for i in range(n + 1)) / P[n]
    return d[n] / P[n]


def brute(l, k):
    """the same by going through all ways to give every point one of k labels"""
    x = list(l)
    best = None

    def rec(i, groups):
        nonlocal best
        if i == len(x):
            v = sum((F(s * p - m * m, p) for p, m, s in groups), F(0))
            best = v if best is None else min(best, v)
            return
        p, t = l[x[i]], x[i]
        for g in range(len(groups)):
            a = groups[g]
            rec(i + 1, groups[:g] + [(a[0] + p, a[1] + p * t, a[2] + p * t * t)] + groups[g + 1:])
        if len(groups) < k:
            rec(i + 1, groups + [(p, p * t, p * t * t)])
    rec(0, [])
    return best / total(l)


def add(a, b):
    r = {}
    for s, p in a.items():
        for t, q in b.items():
            r[s + t] = r.get(s + t, 0) + p * q
    return r


def sym(half, step=1):
    """symmetric law: half = weights at 0, 1, 2, ..."""
    r = {i * step: w for i, w in enumerate(half) if w}
    r.update({-t: w for t, w in list(r.items())})
    return r


def ratio(X, Y, k):
    return D(add(X, Y), k) / (D(X, k) + D(Y, k))


def var(l):
    n = total(l)
    m = F(sum(p * t for t, p in l.items()), n)
    return F(sum(p * t * t for t, p in l.items()), n) - m * m


# ---------- 1. the example by hand ----------
X = sym([4, 1])
Z = add(X, X)
ok(D(X, 2) == brute(X, 2) == F(2, 15) and D(Z, 2) == brute(Z, 2) == F(62, 243), "example")
print("1. X and Y with values -1, 0, 1 and chances 1/6, 4/6, 1/6, k = 2: D(X) + D(Y) =", 2 * D(X, 2), "= %.4f" % (2 * D(X, 2)),
      "| D(X+Y) =", D(Z, 2), "= %.4f" % D(Z, 2))
A, B = {0: 1, 1: 2, 2: 1}, {-1: 1, 0: 8, 1: 1}
print("   another example: 0, 1, 2 with 1/4, 1/2, 1/4 and -1, 0, 1 with 1/10, 8/10, 1/10:", D(A, 2) + D(B, 2), ">", D(add(A, B), 2))
ok(ratio(A, B, 2) < 1, "second example")
row = []
for n in range(1, 500):
    row.append(ratio(sym([1000 - 2 * n, n]), sym([1000 - 2 * n, n]), 2) < 1)
last = row.index(False)
ok(all(row[:last]) and not any(row[last:]), "one threshold")
print(f"   chances p, 1-2p, p for p = 0.001, ..., 0.499: the inequality fails exactly for p <= {last / 1000}")

# ---------- 2. two equal laws for k = 2, 3, 4, 5 ----------
print("2. X and Y with the same symmetric law, weights at 0, 1, 2, ...")
for k, half in ((2, [4, 1]), (3, [3, 2, 0, 1]), (3, [4, 4, 1, 0, 1]), (4, [9, 4, 1, 1]), (5, [6, 8, 6, 0, 1])):
    X = sym(half)
    if len(X) <= 7:
        ok(D(X, k) == brute(X, k), "brute force")
    d, z = D(X, k), D(add(X, X), k)
    ok(z < 2 * d, f"example {k} {half}")
    print(f"   k = {k}: weights {half}, total {total(X)}: 2 D(X) = {2 * d} = {float(2 * d):.5f}, D(X+Y) = {z} = {float(z):.5f}, ratio {float(z / (2 * d)):.4f}")

# ---------- 3. upper bounds for the best constant ----------
def pm(h):
    """symmetric law from pairs (value, weight)"""
    return {s * t: w for t, w in h for s in (1, -1)}


X2, Y2 = pm([(3, 3), (15, 5), (71, 1)]), pm([(0, 3), (7, 3), (39, 7)])
X3 = pm([(14, 28), (28, 11), (48, 13), (123, 7)])
ok(all(D(l, k) == brute(l, k) for l, k in ((X2, 2), (Y2, 2), (X3, 3))), "brute force, best laws")
r2, r3 = ratio(X2, Y2, 2), ratio(X3, X3, 3)
ok(D(X2, 2) == F(31712, 81) and D(Y2, 2) == F(100527, 368) and D(add(X2, Y2), 2) == F(23068076, 42849), "values for k = 2")
ok(D(X3, 3) == F(30450228, 45253) and D(add(X3, X3), 3) == F(10223927656, 9778129), "values for k = 3")
ok(r2 < F(81, 100) and r3 < F(777, 1000), "upper bounds")
print(f"3. best laws found: ratio {float(r2):.5f} < 0.81 for k = 2, ratio {float(r3):.5f} < 0.777 for k = 3")

# ---------- 4. one more far point (Lemma of Section 5) ----------
print("4. from k to k+1 with one far point: k = 3 out of the example for k = 2, chance 1/n^4 at distance n^3")
for n in (4, 8, 16, 32):
    X = {t: w * (n**4 - 1) for t, w in sym([4, 1]).items()}
    X[n**3] = 6
    print(f"   n = {n}: ratio {float(ratio(X, X, 3)):.5f}")
ok(ratio(X, X, 3) < F(965, 1000), "far point")

# ---------- 5. the lower bound D(X+Y) >= (D(X)+D(Y)) / (1 + sqrt(1 - kappa)) and the inequality before it ----------
rng = random.Random(5)
cnt, tight = 0, 9
for _ in range(1500):
    k = rng.choice((1, 2, 2, 3, 4))
    X, Y = ({rng.randrange(-9, 10): rng.choice((1, 1, 2, 5, 20)) for _ in range(rng.randrange(k + 1, k + 6))} for _ in "ab")
    dx, dy, dz, v = D(X, k), D(Y, k), D(add(X, Y), k), var(X) + var(Y)
    ok(dz >= max(dx, dy), "maximum")
    ok(dz * dz <= v * (2 * dz - dx - dy), "lower bound")
    if k == 1:
        ok(dz == dx + dy, "variance")
    elif dx + dy:
        tight = min(tight, float(dz / (dx + dy)) * (1 + sqrt(1 - (dx + dy) / v)))
    cnt += 1
print(f"5. {cnt} random pairs, k = 1, ..., 4: D(X+Y) >= max(D(X), D(Y)) and D(X+Y)^2 <= V (2 D(X+Y) - D(X) - D(Y)); nearest case {tight:.3f} (bound: 1)")

# ---------- 6. normal + Laplace, k = 2 ----------
Phi = lambda t: erfc(-t / sqrt(2)) / 2


def nl(s):
    """X standard normal, Y Laplace with density exp(-|y|/s)/(2s): bound for D(X+Y) with the points +-E|X+Y|, and D(X) + D(Y)"""
    A = sqrt(2 / pi) + 2 * s * exp(1 / (2 * s * s)) * Phi(-1 / s)
    return 1 + 2 * s * s - A * A, 1 - 2 / pi + s * s


n, h = 4000, 60 / 4000                          # test of the formula for E|X+Y|, s = 3/4: E|X+t| averaged over the Laplace law
f = lambda t: (sqrt(2 / pi) * exp(-t * t / 2) + t * (1 - 2 * Phi(-t))) * exp(-t / .75) / .75
num = h / 3 * sum((1 if i in (0, n) else 4 if i % 2 else 2) * f(i * h) for i in range(n + 1))
ok(abs(num - sqrt(1 + 2 * .5625 - nl(.75)[0])) < 1e-6, "formula for E|X+Y|")
u, v = nl(.75)
ok(u < v, "normal and Laplace")
print(f"6. X standard normal, Y Laplace with scale 3/4, k = 2: D(X) + D(Y) = {v:.4f}, D(X+Y) <= {u:.4f}, ratio {u / v:.4f}")

# ---------- 7. what must fail ----------
planted = [ratio(sym([1, 1]), sym([1, 1]), 2) >= 1,                                       # the uniform law on -1, 0, 1 is no example
           D(sym([4, 1]), 2) != var(sym([4, 1])),                                         # k-variance is not the variance
           D(add(X3, X3), 3) < F(8, 10) * 2 * D(X3, 3),                                   # the constant 0.8 is too large
           not all(dz * dz <= F(9, 10) * v * (2 * dz - dx - dy) for dx, dy, dz, v in      # the lower bound with 0.9 V is wrong (k = 1)
                   [(var(A), var(B), var(add(A, B)), var(A) + var(B))])]
for t in planted:
    ok(t, "planted error not seen")
print(f"7. {len(planted)} planted errors are caught")
print("ALL TESTS PASS")
