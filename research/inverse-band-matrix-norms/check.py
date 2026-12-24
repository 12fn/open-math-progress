"""Checks for README.md and PROOF.md: norms of inverses of positive definite band matrices.
Standard Python only, exact fractions, except where a line says "decimal". Run: python3 check.py"""
from fractions import Fraction as F
from math import isqrt, pi, sqrt, tanh
from random import Random


def ok(cond, what):
    if not cond:
        raise SystemExit("FAILED: " + what)


def form(rows, n, e):
    """The matrix of the sum of (a x_i - b x_(i+1))^2, i = 0, 1, ..., plus e |x|^2, as (diagonal, side diagonal)."""
    d, o = [F(e)] * n, [F(0)] * (n - 1)
    for i, (a, b) in enumerate(rows):
        d[i] += a * a
        d[i + 1] += b * b
        o[i] -= a * b
    return d, o


def times(A, x):
    d, o = A
    n = len(d)
    return [d[i] * x[i] + (o[i - 1] * x[i - 1] if i else 0) + (o[i] * x[i + 1] if i < n - 1 else 0) for i in range(n)]


def pivots(A, shift=0):
    d, o = A
    p = [d[0] - shift]
    for i in range(1, len(d)):
        if p[-1] == 0:
            return None
        p.append(d[i] - shift - o[i - 1]**2 / p[-1])
    return p


def solve(A, y):
    """Solution of A x = y by elimination; A is positive definite."""
    d, o = A
    p, z = pivots(A), [F(y[0])]
    ok(all(q > 0 for q in p), "positive definite")
    for i in range(1, len(d)):
        z.append(y[i] - o[i - 1] / p[i - 1] * z[-1])
    x = [z[-1] / p[-1]]
    for i in range(len(d) - 2, -1, -1):
        x.append((z[i] - o[i] * x[-1]) / p[i])
    return x[::-1]


def inverse(A):
    n = len(A[0])
    return [solve(A, [int(i == j) for j in range(n)]) for i in range(n)]


def rownorm(B):
    return max(sum(map(abs, r)) for r in B)


def one(n, s, e):
    """The matrix A(n, s, e) of the page: (s x_0 - x_1)^2 + (x_1 - x_2)^2 + ... + e |x|^2."""
    return form([(s if i == 0 else 1, 1) for i in range(n - 1)], n, e)


def two(L, s, e):
    """The matrix with a long arm on both sides of the special index L."""
    return form([(s if i == L else 1, s if i + 1 == L else 1) for i in range(2 * L)], 2 * L + 1, e)


def smallest_is(A, e, v):
    """e is the smallest eigenvalue, with the eigenvector v: A - e is a sum of squares by construction."""
    return times(A, v) == [e * t for t in v]


print("1. The example with five rows")
A = form([(1, 1), (2, 1), (1, 2), (1, 1)], 5, 1)
A = ([F(t) for t in (2, 6, 3, 6, 2)], [F(t) for t in (-1, -2, -2, -1)])
ok(A == form([(1, 1), (2, 1), (1, 2), (1, 1)], 5, 1), "sum of squares")
ok(times(A, [15, 13, 23, 13, 15]) == [17] * 5 and smallest_is(A, 1, [1, 1, 2, 1, 1]), "products by hand")
B = inverse(A)
ok(min(map(min, B)) >= 0 and rownorm(B) == F(23, 17), "row sum")
print("   largest row sum of the inverse: 23/17, largest eigenvalue of the inverse: 1")

print("2. The family: row 0 of the inverse, exactly")
print("      n   s      limit   ratio for e = 2/(n(n-1))   lower bound (1 + sqrt n)/4")
for n in (4, 9, 16, 25, 100, 400):
    q = isqrt(n)
    s = F(1, 1 + q)
    v = [1] + [s] * (n - 1)
    ok(sum(v) / sum(t * t for t in v) == F(1 + q, 2), "the number (1 + sqrt n)/2")
    for e in (F(2, n * (n - 1)), F(1, 10**9)):
        A = one(n, s, e)
        ok(smallest_is(A, e, v), "eigenvector")
        u = solve(A, [1] * n)
        ratio = max(u) * e
        ok(u[0] == max(u) and min(u) > 0, "row 0")
        ok(F(1 + q, 2) / (1 + e * F(n * (n - 1), 2)) <= ratio < F(1 + q, 2), "both bounds")
        c = [F(1), 1 + e]
        for _ in range(n - 2):
            c.append((2 + e) * c[-1] - c[-2])
        r = sum(c[:n - 1]) / c[n - 1]
        ok(ratio == (1 + s * r) / (1 + s * s * r), "closed form")
        if e > F(1, 10**8):
            print(f"   {n:4}  1/{1 + q:<3}  {(1 + q) / 2:6}   {float(ratio):10.6f}   {(1 + q) / 4:26}")
        else:
            ok(F(1 + q, 2) - ratio < F(1, 10**3), "near the limit")

print("3. The vector u of the proof")
for n in range(2, 12):
    for s in (F(0), F(1, 7), F(1, 3), F(1)):
        for e in (F(1, 50), F(1, 3), F(4)):
            L = n - 1
            c, g = (1 + L * s) / (1 + L * s * s), (1 - s) / (1 + L * s * s)
            w = [g * F(2 * L * j - j * (j - 1), 2) for j in range(n)]
            u = [c / e + w[0]] + [c * s / e + w[j] for j in range(1, n)]
            ok(times(one(n, s, e), u) == [1 + e * t for t in w], "A u = 1 + e w")
            ok(all(0 <= t <= F(n * L, 2) for t in w), "0 <= w <= n(n-1)/2")
print("   A u = 1 + e w and 0 <= w <= n(n-1)/2 for n = 2, ..., 11")

print("4. The bound (1 + sqrt n)/2 and the inequality with the constant 2, for 400 random matrices")


def below(A, x):
    """number of eigenvalues below x (Sylvester)"""
    p = pivots(A, x)
    return None if p is None else sum(t < 0 for t in p)


def enclose(A):
    """rational numbers just below the smallest and just above the largest eigenvalue"""
    n, top = len(A[0]), max(map(sum, zip(A[0], [0] + [abs(t) for t in A[1]], [abs(t) for t in A[1]] + [0]))) + 1
    out = []
    for want in (1, n):
        lo, hi = F(0), F(top)
        for step in range(40):
            mid = (lo + hi) / 2
            k = below(A, mid)
            if k is None:
                mid += (hi - lo) / 1000
                k = below(A, mid)
            if k >= want:
                hi = mid
            else:
                lo = mid
        out.append(lo if want == 1 else hi)
    return out


rng, worst, worst2 = Random(1986), 0, 0
for t in range(400):
    n = rng.randint(2, 7)
    A = form([(rng.randint(-4, 4), rng.randint(1, 4)) for i in range(n - 1)], n, F(1, rng.choice((1, 10, 100, 1000))))
    lo, hi = enclose(A)
    B, mu = inverse(A), 1 / lo
    R = rownorm(B)
    worst = max(worst, float(R / mu) / ((1 + sqrt(n)) / 2))
    ok((2 * R / mu - 1)**2 <= n, "at most (1 + sqrt n)/2")
    ok(R**4 <= 144 * hi * mu**5, "constant 2 sqrt 3")
    ok(max(sum((j - i)**2 * B[i][j]**2 for j in range(n)) for i in range(n)) <= hi * mu**3, "weighted sum")
    worst2 = max(worst2, float(R**4 / (hi * mu**5))**.25)
print(f"   ratio / ((1 + sqrt n)/2) at most {worst:.4f}; ratio / cond^(1/4) at most {worst2:.4f}")

print("5. Tridiagonal matrices with a large condition number: the ratio comes near cond^(1/4) / 2 (decimal, limits for long arms)")
ok(sqrt(2 * pi / tanh(pi)) < 2.52, "2.52")
for k in (2, 10, 100, 1000):
    q = 1 - F(1, k)
    e, r = (1 - q)**2 / q, q / (1 - q)
    kappa = (4 + e) / e
    s = 1 / sqrt(2 * r)
    x = (1 + 2 * s * r) / (1 + 2 * s * s * r)
    print(f"   q = {float(q):.3f}: cond {float(kappa):12.1f}   ratio {float(x):8.4f}   ratio / cond^(1/4) = {float(x) / float(kappa)**.25:.4f}")
for L, s, e in ((3, F(1, 3), F(1, 5)), (6, F(1, 4), F(1, 50)), (12, F(1, 5), F(1, 300))):
    c = [F(1), 1 + e]
    while len(c) < L + 1:
        c.append((2 + e) * c[-1] - c[-2])
    r = sum(c[:L]) / c[L]
    ok(solve(two(L, s, e), [1] * (2 * L + 1))[L] * e == (1 + 2 * s * r) / (1 + 2 * s * s * r), "closed form, two arms")

print("6. Bounded integers, and diagonal 1")
for m in range(1, 6):
    N = 4**m
    v = [F(2**(m - j)) for j in range(m + 1)] + [F(1)] * N
    M = form([(1, 2)] * m + [(1, 1)] * N, m + N + 1, 0)
    ok(times(M, v) == [0] * len(v) and max(M[0]) == 5 and min(M[0]) == 1 and min(M[1]) == -2, "kernel and entries")
    w2, x = [t * t * d for t, d in zip(v, M[0])], sum(v) * max(v) / sum(t * t for t in v)
    y = sum(sqrt(t) for t in w2) * sqrt(max(w2)) / float(sum(w2))
    ok(7 * x >= 3 * 2**m and y >= float(x) / 5, "large ratio")
    print(f"   m = {m}: size {len(v):5}   limit of the ratio {float(x):7.4f}   with diagonal 1 (decimal) {y:7.4f}")

print("7. Planted errors")
A = form([(1, 1), (2, 1), (1, 2), (1, 1)], 5, 1)
bad = [times(A, [15, 13, 22, 13, 15]) == [17] * 5,
       rownorm(inverse(A)) <= 1,
       F(1 + 20, 2) < max(solve(one(400, F(1, 21), F(1, 10**9)), [1] * 400)) * F(1, 10**9),
       smallest_is(one(9, F(1, 4), F(1, 7)), F(1, 7), [1] * 9)]
ok(not any(bad), "a planted error was accepted")
print(f"   {len(bad)} false statements recognised")
print("ALL CHECKS PASSED")
