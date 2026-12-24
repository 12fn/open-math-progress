"""Checks for PROOF.md: the Perron root of the layer-cake comparison matrices of even order.
Exact fractions only decide; floating point is used only to guess test vectors. Standard Python, no packages.
An enclosure of a Perron root: for a positive matrix A and any positive vector u, the root lies between the
smallest and the largest of the numbers (A u)_i / u_i."""
from fractions import Fraction as F
from itertools import permutations, product
from math import sqrt


def LPC(x, n):
    y = 1 / F(x)
    x = F(x)
    return [[F(1) if i == j else (x if (j - i) % 2 else y) if j > i else (y if (i - j) % 2 else x)
             for j in range(n)] for i in range(n)]


def T(n, r):
    a, b = (1 + r) ** n, (1 - r) ** n
    return (a - b) / (a + b)


def enclose(A, steps=60):
    """Rational lower and upper bound for the Perron root of the positive matrix A."""
    n = len(A)
    B = [[float(a) for a in row] for row in A]
    v = [1.0] * n
    for _ in range(steps):
        w = [sum(b * z for b, z in zip(row, v)) for row in B]
        t = max(w)
        v = [(z / t + z0) / 2 for z, z0 in zip(w, v)]
    u = [F(int(z * 2 ** 40) + 1) for z in v]
    q = [sum(a * z for a, z in zip(row, u)) / u[i] for i, row in enumerate(A)]
    return min(q), max(q)


def radii(x, n):
    x = F(x)
    return F(n, 2) * (x + 1 / x) - x, F(n, 2) * (x + 1 / x) - 1 / x


def bounds_hold(lo, hi, r, R, lower=lambda r, R: 2 * r * R / (r + R), square=lambda r, R: r * R):
    """1 + H(r,R) < root < 1 + G(r,R) for every number in [lo, hi], exactly"""
    return 1 + lower(r, R) < lo and hi > 1 and (hi - 1) ** 2 < square(r, R)


# 1. the row identities
def rows_ok(A, x, n):
    x = F(x)
    y = 1 / x
    for i in range(n - 1):
        for j in range(n):
            if A[i][j] + A[i + 1][j] != x + y + (1 - x) * (j == i) + (1 - y) * (j == i + 1):
                return False
    return all(A[0][j] - A[-1][j] == (1 - y) * (j == 0) + (x - 1) * (j == n - 1) for j in range(n))


assert all(rows_ok(LPC(x, n), x, n) for n in range(4, 21, 2) for x in (F(3, 2), 2, 7))
print("1. the two row identities hold (exact, n = 4 to 20)")


# 2. the eigenvector.  (LPC - 1)/c = J - 1 + g K with g = s/c, so with a rational q all numbers are rational
def eigen_ok(q, n, sign=1):
    r = (q - 1) / (q + 1)
    m = n - sign * r * T(n, r)                      # m/c
    g = r * m                                       # s/c
    if not 0 < g < 1:
        return None
    v = [1 + (q - 1) / (1 + q ** n) * (-q) ** i for i in range(n)]
    if min(v) <= 0:
        return False
    for i in range(n):
        s = sum(v[j] * (1 + g * (1 if (j - i) % 2 else -1) * (1 if j > i else -1)) for j in range(n) if j != i)
        if s != (m - 1) * v[i]:
            return False
    return True


done = [eigen_ok(1 + F(k, 20 * n), n) for n in range(4, 21, 2) for k in range(1, 60, 7)]
assert False not in done and done.count(True) > 40
print(f"2. the explicit vector is a positive eigenvector and its root solves the equation (exact, {done.count(True)} cases)")

# 3. the bounds for T
for n in range(1, 31):
    for k in range(1, 20):
        r = F(k, 20)
        t = T(n, r)
        assert n * r / (1 + (n * n - 1) * r * r / 3) <= t <= n * r and t < 1
        assert T(n + 1, r) == (t + r) / (1 + r * t)
print("3. the addition rule and the two bounds for T hold (exact, 570 cases)")

# 4. Hypothesis 6
XS = (F(101, 100), F(11, 10), F(3, 2), 2, 3, 4, 5, 6, 7, 8, 9, 50, 1000)
NS = (4, 6, 8, 10, 12, 16, 24, 40)
E = {(x, n): enclose(LPC(x, n)) for x in XS for n in NS}
assert all(hi - lo < F(1, 10 ** 8) * lo for lo, hi in E.values())
assert all(bounds_hold(*E[x, n], *radii(x, n)) for x in XS for n in NS)
assert all(E[x, n][1] < E[z, n][0] for n in NS for x, z in zip(XS, XS[1:]))
assert all(E[x, n][1] < E[x, k][0] for x in XS for n, k in zip(NS, NS[1:]))
print(f"4. Hypothesis 6 holds strictly in {len(E)} cases, and the root grows with x and with n (rigorous enclosures)")
for (x, n), (lo, hi) in E.items():                  # the consistency index, see PROOF.md, Section 6
    c, s = (x + 1 / F(x)) / 2, (x - 1 / F(x)) / 2
    top = s * s / (c * (n - 1) ** 2)
    assert top / 2 < (c - 1) - (hi - n) / (n - 1) and (c - 1) - (lo - n) / (n - 1) < top
print("   the loss of the consistency index lies between L/2 and L, L = (s^2/c)/(n-1)^2")

# 5. the 24 roots printed in Table 1 of the paper, up to one unit of the last digit
TABLE = {4: "4.644739 5.762638 7.015566 8.324670 9.662277 11.01628 12.38058 13.75175",
         6: "7.181572 9.181326 11.39625 13.69842 16.04441 18.41549 20.80228 23.19954",
         12: "14.71627 19.25901 24.26352 29.45326 34.73569 40.07111 45.43966 50.83030"}
for n, line in TABLE.items():
    for x, s in zip(range(2, 10), line.split()):
        ulp = F(1, 10 ** len(s.split(".")[1]))
        assert F(s) - ulp < E[x, n][0] and E[x, n][1] < F(s) + ulp
print("5. all 24 roots in Table 1 of the paper agree")
lo, hi = E[2, 4]
print(f"   n = 4, x = 2: root {float(lo):.6f}, bounds 4.600000 and {1 + sqrt(13.5):.6f}, index {float((lo - 4) / 3):.4f}")


# 6. x = 2: all matrices with entries 2 and 1/2 off the diagonal, n = 4 and n = 6.
# The options are numbered so that the first one wins most comparisons, and wins them against 2, ..., k+1.
def corners(n, x=2):
    top = LPC(x, n)
    target = enclose(top)[0]
    x = F(x)
    pairs = [(i, j) for i in range(1, n) for j in range(i + 1, n)]
    total = same = 0
    for k in range((n + 1) // 2 if n > 2 else 1, n):
        for bits in product((x, 1 / x), repeat=len(pairs)):
            A = [[F(1)] * n for _ in range(n)]
            for j in range(1, n):
                A[0][j] = x if j <= k else 1 / x
                A[j][0] = 1 / A[0][j]
            for (i, j), b in zip(pairs, bits):
                A[i][j], A[j][i] = b, 1 / b
            wins = [sum(a > 1 for a in row) for row in A]
            if max(wins) > k:
                continue
            total += 1
            if max(wins) == n // 2 and min(wins) == n // 2 - 1:
                for p in permutations(range(n)):    # the same matrix with other numbers?
                    if all(A[p[i]][p[j]] == top[i][j] for i in range(n) for j in range(i)):
                        same += 1
                        break
                else:
                    assert enclose(A, 25)[1] < target
            else:
                assert enclose(A, 25)[1] < target
    return total, same


for n in (4, 6):
    total, same = corners(n)
    print(f"6. n = {n}, x = 2: {total} matrices with entries 2 and 1/2, {same} are the layer-cake matrix with other numbers,"
          " all others have a smaller root")

# 7. planted errors must be caught
A = LPC(2, 6)
A[1][3], A[3][1] = A[3][1], A[1][3]
caught = [not rows_ok(A, 2, 6),
          not bounds_hold(*enclose(A), *radii(2, 6)),
          not eigen_ok(F(21, 20), 6, sign=-1),
          not bounds_hold(*E[2, 4], *radii(2, 4), lower=lambda r, R: (r + R) / 2),
          not bounds_hold(*E[2, 4], *radii(2, 4), lower=lambda r, R: 2 * r * R / (r + R) + F(1, 20)),
          not bounds_hold(*E[2, 4], *radii(2, 4), square=lambda r, R: r * R * F(98, 100)),
          not bounds_hold(*E[2, 4], *radii(2, 6)),
          not bounds_hold(*enclose(LPC(2, 5)), *radii(2, 5)),
          not all(n * F(1, 5) / (1 + (n * n - 1) * F(1, 25) / 4) <= T(n, F(1, 5)) for n in range(1, 20))]
assert all(caught), caught
print(f"7. {len(caught)} planted errors are caught")
print("ALL TESTS PASS")
