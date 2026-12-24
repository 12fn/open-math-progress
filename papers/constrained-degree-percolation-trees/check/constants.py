"""The numbers used in the proofs, checked with exact fractions, and a test of the inequalities on grids. Standard library only.
The grid tests are floating-point tests on examples, not proofs. The proofs are in the paper."""
from fractions import Fraction as Q
from math import comb, factorial, exp


def e(x, up):
    "rational bound for exp(x), from above if up, else from below"
    if x < 0:
        return 1 / e(-x, not up)
    s, t = Q(0), Q(1)
    for j in range(1, 40):
        s, t = s + t, t * x / j
    return s + 2 * t if up else s


def check(name, small, large):
    assert small < large, name
    print(f"  {name}: {float(small):.5f} < {float(large):.5f}")


print("constants, exact fractions")
X = Q(32, 25)                                                                        # 1.28
check("Lemma 6, x = 1.28", 1, 2 / X * (3 - (X * X + 3 * X + 3) * e(-X, True)))
check("Lemma 6, d = k = 3, t = 0.4", 1, 3 * Q(2, 5) - Q(3, 2) * Q(2, 5) ** 3)
check("Theorem 2, step in k", X / 2 * e(X - 1, True), 1)
check("Theorem 2, step in d, d = 2", 3 * Q(1, 4), 1)
check("Theorem 2, step in d, d = 3", 8 * Q(4, 25), 1 + Q(2, 5))
check("Theorem 2, step in d, d = 4", 15 * (X / 4) ** 2, 1 + 2 * X / 4)
V = Q(253, 200)                                                                      # 1.265
check("Theorem 3 (A), S_1", 0, 3 - 3 * V + V * V / 2)
check("Theorem 3 (A), S_2", 0, 5 - 3 * V * V + 2 * V**3 / 3)
check("Theorem 3 (A), S_3", 3 * V**3, 1 + 2**3)
check("Theorem 3 (A), k >= 4", Q(4, 3), (2 / X) ** 2)
z = Q(63, 50)                                                                        # 1.26
check("Theorem 3 (B)", X - (1 - z**3 / 24) ** 3 * z**4 / 108, V)
check("Theorem 3 (C)", X * X, 2)
check("Theorem 4, exp(k eta), k = 4", e(Q(4, 15) * (1 + Q(16, 15)), True), 1 + Q(16, 15))
x = Q(13, 10)
check("Theorem 5, F(1.3)", 1, x - x**4 / 12)
left = (1 + x) * 2 / (1 - x / 5)
right = (1 - 2 * x**3 / 24) * (1 + (1 + x) * e(-x, False)) * 6
check("Theorem 5, left factor", left, Q(622, 100))
check("Theorem 5, right factor", Q(79, 10), right)
x = Q(23, 20)                                                                        # 1.15
check("Remark, F(1.15)", 1, x - x**4 / 12)
check("Remark, left factor", (1 + x) * 2 / (1 - x / 5), Q(56, 10))
check("Remark, 2 P(N >= 2)", 2 * (1 - (1 + x) * e(-x, False)), Q(64, 100))
check("Remark, eta", 2 * Q(64, 100) * x * e(x, True) / 4, Q(117, 100))
check("Remark, right factor", Q(56, 10), (1 + (1 + x) * e(-x, False)) * (6 - Q(117, 100)))

print("inequalities on grids, floating point")
b = lambda n, j, p: comb(n, j) * p**j * (1 - p) ** (n - j)
low = lambda n, m, p: sum(b(n, j, p) for j in range(m + 1))
high = lambda n, m, p: sum(b(n, j, p) for j in range(m, n + 1))
count = 0
for d in range(3, 25):
    for k in range(3, d + 1):
        g, n = 0.0, 80                       # n steps up to t = 1.28/d
        s = 1.28 / d / n
        for i in range(1, n + 1):
            mid = g + s / 2 * (1 - high(d, k, g))
            g += s * (1 - high(d, k, mid))
            t = i * s
            # step in k, written with upper tails because they are small
            assert high(d - 1, k, t) < high(d - 1, k - 1, g)
            assert (t - g) / t <= d * t / (2 * k)
            count += 2
        top = 0.4 if d == 3 else 1.28 / d
        for i in range(1, 51):
            g = top * i / 50
            assert (d + 1) * g * b(d - 1, k - 2, g) < low(d - 1, k - 2, g)
            count += 1
for k in range(3, 21):
    top = 1.265 if k == 3 else 1.28
    for d in list(range(k, 60)) + [200, 1000]:
        w = lambda d, v: comb(d - 1, k - 1) * (1 - v / d) ** (d - k) / d ** (k - 1)
        for i in range(41):
            v = top * i / 40
            assert w(d + 1, v) > w(d, v)
            assert (k - 1) * v ** (k - 2) * w(d, v) <= 1
            count += 2
print(f"  {count} comparisons, no violation")


def mixed(law, steps=1500):
    "Remark: Hilbert-Schmidt norm, squared, at the time x0 with F(x0) = 1; law maps a constraint to its probability"
    tail = lambda y, j: 1 - exp(-y) * sum(y**i / factorial(i) for i in range(j))
    s = 1.0 / steps
    y = F = x = norm = 0.0
    while True:
        a = 1 - sum(q * tail(y, k) for k, q in law.items())
        m = y + s / 2 * a
        am = 1 - sum(q * tail(m, k) for k, q in law.items())
        if F + s * am * am >= 1:
            return norm
        norm += 2 * s * (x + s / 2) * (1 - sum(q * tail(m, k - 1) for k, q in law.items())) ** 2
        y, F, x = y + s * am, F + s * am * am, x + s


laws = [{3: 1}, {4: 1}, {5: 1}, {3: 0.5, 4: 0.5}, {3: 0.1, 6: 0.9}, {3: 0.01, 9: 0.99}, {3: 0.2, 5: 0.3, 8: 0.5}]
values = [mixed(q) for q in laws]
assert max(values) < 1
print("  bound for the squared eigenvalue at x0:", " ".join(f"{v:.4f}" for v in values))
