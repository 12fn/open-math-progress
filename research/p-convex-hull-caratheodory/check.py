"""Checks for the page on p-convex hulls. Standard Python only, under a second.
Sections 1, 3 and 4 are exact. Section 2 uses exact fractions for the points and coefficients and floating point
only for the comparison of a sum of p-th powers with 1. The proof does not use this program."""
import random
from fractions import Fraction as F
from itertools import combinations

random.seed(1224)


def combine(points, coeff):
    return tuple(sum(c * q[k] for c, q in zip(coeff, points)) for k in range(len(points[0])))


def kernel(rows, m):
    """basis of {e : sum e_i row_i = 0} and rank, for m vectors 'rows' (exact)"""
    dim = len(rows[0])
    M = [[F(rows[i][k]) for i in range(m)] for k in range(dim)]
    piv, r = [], 0
    for c in range(m):
        k = next((k for k in range(r, dim) if M[k][c] != 0), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        M[r] = [v / M[r][c] for v in M[r]]
        for k in range(dim):
            if k != r and M[k][c] != 0:
                M[k] = [a - M[k][c] * b for a, b in zip(M[k], M[r])]
        piv.append(c)
        r += 1
        if r == dim:
            break
    basis = []
    for c in range(m):
        if c not in piv:
            e = [F(0)] * m
            e[c] = F(1)
            for k, q in enumerate(piv):
                e[q] = -M[k][c]
            basis.append(e)
    return basis, r


def solve(points, x):
    """one exact solution l of sum l_i P_i = x, or None"""
    m = len(points)
    basis, _ = kernel(list(points) + [tuple(x)], m + 1)
    for e in basis:
        if e[m] != 0:
            return [-v / e[m] for v in e[:m]]
    return None


def psum(l, p):
    return sum(float(v) ** p for v in l if v > 0)


def on_edge(points, x, p):
    """points: n+1 affinely independent points. The l >= 0 with sum l_i P_i = x form a piece of a line.
    Is the sum of the p-th powers at most 1 at one end and at least 1 at the other?"""
    basis, r = kernel(points, len(points))
    if len(basis) != 1:
        return False
    l, e = solve(points, x), basis[0]
    if l is None:
        return False
    lo = max([-a / b for a, b in zip(l, e) if b > 0], default=None)
    hi = min([-a / b for a, b in zip(l, e) if b < 0], default=None)
    if any(b == 0 and a < 0 for a, b in zip(l, e)) or (lo is not None and hi is not None and lo > hi):
        return False
    ends = [float("inf") if s is None else psum([a + s * b for a, b in zip(l, e)], p) for s in (lo, hi)]
    return min(ends) <= 1 + 1e-9 and max(ends) >= 1 - 1e-9


def short_representation(A, x, p):
    n = len(x)
    for S in combinations(A, n + 1):
        if kernel([q + (1,) for q in S], n + 1)[1] == n + 1 and on_edge(S, x, p):
            return S
    return None


def random_case(n, m, q, with_zero):
    """m different integer points, and x = sum l_i P_i with exact l_i, sum l_i^(1/q) = 1, all l_i > 0"""
    while True:
        A = []
        while len(A) < m:
            v = tuple(random.randint(-6, 6) + (0 if with_zero else 9) for _ in range(n))
            if any(v) and v not in A:
                A.append(v)
        if with_zero:                       # 0 in the hull: make the last point a negative combination of the others
            c = [random.randint(1, 3) for _ in A[:-1]]
            v = tuple(-sum(a * u[k] for a, u in zip(c, A)) for k in range(n))
            if not any(v) or v in A[:-1]:
                continue
            A[-1] = v
        if kernel(A, m)[1] == n:
            break
    k = [random.randint(1, 9) for _ in A]
    l = [F(v, sum(k)) ** q for v in k]
    return A, combine(A, l)


print("1. The example in the plane, p = 1/2 (exact)")
P = [(1, 0), (0, 1), (-1, 0), (0, -1)]
x = (F(3, 16), F(1, 16))
for name, r in (("four points", (F(7, 16), F(5, 16), F(1, 16), F(3, 16))),
                ("three points", (F(1, 2), F(1, 4), F(1, 4), F(0)))):
    l = [v * v for v in r]
    assert sum(r) == 1 and combine(P, l) == x
    print("   ", name + ": coefficients", ", ".join(map(str, l)), "| square roots", ", ".join(map(str, r)), "| sum 1")
# two points: only e1, e2 have x in their cone, with coefficients 3/16 and 1/16
cones = [S for S in combinations(P, 2) if (s := solve(S, x)) and min(s) >= 0]
assert cones == [((1, 0), (0, 1))] and solve(cones[0], x) == [F(3, 16), F(1, 16)]
# sqrt(3/16) + 1/4 < 1 because 3/16 < 9/16
assert F(3, 16) < F(3, 4) ** 2
print("    two points: only (1,0) and (0,1) give x, and then the sum of the square roots is", round(psum(x, .5), 4))

print("2. Random sets with 0 in the hull: is there a representation with n + 1 affinely independent points?")
for n in (1, 2, 3, 4):
    for q in (2, 3, 5):
        good = total = 0
        for _ in range(30 if n < 4 else 12):
            A, x = random_case(n, n + 2 + random.randint(0, 3 if n < 4 else 1), q, True)
            total += 1
            good += short_representation(A, x, 1 / q) is not None
        assert good == total
        print(f"    n = {n}, p = 1/{q}: {good} of {total}")

print("3. Sharpness: the vectors e_1, ..., e_n and (-1, ..., -1). The coefficients of 0 (exact)")
for n in range(1, 8):
    A = [tuple(int(i == j) for j in range(n)) for i in range(n)] + [(-1,) * n]
    basis, r = kernel(A, n + 1)
    assert r == n and len(basis) == 1 and len(set(basis[0])) == 1
print("    n = 1, ..., 7: all n + 1 coefficients are equal, so none is 0")

print("4. Without 0: the numbers 1, 11/10, 12/10 on the line, p = 1/2 (exact)")
A = (F(1), F(11, 10), F(12, 10))
v = sum(F(1, 9) * a for a in A)
print("    coefficients 1/9, 1/9, 1/9 give", v, "; two of the points give at least 1/2")
assert v == F(11, 30) < F(1, 2)
# r^2 + (1-r)^2 >= 1/2 with equality only for r = 1/2
assert all(F(k, 100) ** 2 + F(100 - k, 100) ** 2 >= F(1, 2) for k in range(101))

print("5. False statements must fail")
A, x = P, (F(3, 16), F(1, 16))
bad = [S for S in combinations(P, 2) if (s := solve(S, x)) and min(s) >= 0 and abs(psum(s, .5) - 1) < 1e-9]
assert not bad
print("    'n points are enough' (the example of section 1): recognised as false")
fails = 0
for _ in range(60):
    A, x = random_case(2, 5, 2, False)
    fails += short_representation(A, x, .5) is None
assert fails > 0
print(f"    'the condition on 0 is not needed': fails for {fails} of 60 random sets of five points in the plane")
assert sum((F(1, 2), F(1, 4), F(1, 5))) != 1 and combine(P, (F(1, 4), F(1, 16), F(1, 25), 0)) != (F(3, 16), F(1, 16))
print("    a wrong coefficient in the example: recognised as false")
print("ALL CHECKS PASS")
