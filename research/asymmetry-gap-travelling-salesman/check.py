"""Exact tests for the page on the asymmetry gap of the travelling salesman problem. Standard library only.

S, C(u), ST and the gap d = S(C(u*))/ST(C) are taken from the definitions of Jeromin and Koerner (1988).
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import random
import sys
from fractions import Fraction as F
from itertools import combinations, permutations


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def sign(x):
    return (x > 0) - (x < 0)


def triangle(c):
    return all(c[i][j] <= c[i][k] + c[k][j] for i, j, k in permutations(range(len(c)), 3))


def S(c):                                           # definition on p. 303; None stands for infinity
    best = F(1)
    for i, j in permutations(range(len(c)), 2):
        if sign(c[i][j]) != sign(c[j][i]):
            return None
        if c[j][i] != 0:
            best = max(best, F(c[i][j]) / c[j][i])
    return best


def shifted(c, u):                                  # c(u)_ij = c_ij - u_i + u_j
    n = len(c)
    return [[c[i][j] - u[i] + u[j] if i != j else 0 for j in range(n)] for i in range(n)]


def length(c, z):
    return sum(c[z[i]][z[(i + 1) % len(z)]] for i in range(len(z)))


def ratio(c, sizes):
    """Largest length(Z)/length(Z reversed) over the directed cycles with the given numbers of nodes."""
    best = F(1)
    for k in sizes:
        for nodes in combinations(range(len(c)), k):
            for rest in permutations(nodes[1:]):
                z = (nodes[0],) + rest
                a, b = length(c, z), length(c, z[::-1])
                need(0 <= a <= (k - 1) * b, "length of a cycle against its reversal")
                if b:
                    best = max(best, F(a) / b)
    return best


def potential(c, s):
    """u with c(u)_ij <= s c(u)_ji for all i, j (longest paths), or None if there is none."""
    n = len(c)
    u = [F(0)] * n
    for _ in range(n + 1):
        change = False
        for i, j in permutations(range(n), 2):
            w = u[j] + (c[i][j] - s * c[j][i]) / (1 + s)
            if u[i] < w:
                u[i] = w
                change = True
        if not change:
            return u
    return None


def gap(c):
    """S(C(u*)), ST(C) and d(C); the first one is checked from the definition."""
    n = len(c)
    need(triangle(c), "triangle inequality")
    s, st = ratio(c, range(3, n + 1)), ratio(c, [n])
    u = potential(c, s)
    need(u is not None and S(shifted(c, u)) == s, "a vector u with S(C(u)) = s")
    if s > 1:
        need(potential(c, 1 + (s - 1) * F(999, 1000)) is None, "no smaller s")
    return s, st, s / st


def bound(n):                                       # the conjectured bound, p. 307
    return F(n * n, 4 * (n - 1)) if n % 2 == 0 else F(n + 1, 4)


def example(n, up, down, far):
    return [[0 if i == j else far if n - 1 in (i, j) else up if i < j else down for j in range(n)] for i in range(n)]


# 1. The two examples with four towns.
c = example(4, 1, 0, 3)
need(gap(c) == (2, F(4, 3), F(3, 2)) and bound(4) == F(4, 3), "first example")
u = [F(2, 3), F(1, 3), F(0), F(1, 3)]
need(S(shifted(c, u)) == 2, "the vector u of the page")
print("four towns, distances 1, 0, 3:    S = 2, ST = 4/3, gap 3/2, conjectured bound 4/3")
c = example(4, 10, 1, 100)
need(gap(c) == (F(7, 4), F(110, 101), F(707, 440)), "second example")
print("four towns, distances 10, 1, 100: S = 7/4, ST = 110/101, gap 707/440 =", round(707 / 440, 4))

# 2. The family of the theorem, and the authors' own example (7).
for n in range(4, 8):
    row = []
    for M in (1, 2, 3, n, 1000):
        s, st, d = gap(example(n, 1, 0, M))
        need(s == n - 2 and st == 1 + F(n - 2, 2 * M) and d == F(2 * M * (n - 2), 2 * M + n - 2), "family")
        row.append(str(d))
    need(gap(example(n, 1, 0, n))[2] > bound(n), "M = n is enough")
    need(gap(example(n, F(10001, 10000), F(1, 10000), 1000))[2] > n - 2 - F(3, 100), "positive distances")
    print("n =", n, " gap for M = 1, 2, 3, n, 1000:", ", ".join(row), "; conjectured bound", bound(n))
for n in range(3, 8):
    for k in range(1, n):
        c = [[0 if i == j or (i > j and j < k) else 1 for j in range(n)] for i in range(n)]
        need(gap(c)[2] == F(k * (n - k), n - 1), "example (7)")
print("example (7) of the authors: gap k(n-k)/(n-1) for n = 3 to 7")

# 3. Random matrices with the triangle inequality, zeros and negative entries included.
random.seed(3)
N = 1500
for r in range(N):
    n = random.choice((3, 4, 4, 5, 5, 6))
    top = random.choice((1, 2, 5, 30))
    c = [[0 if i == j else F(random.randint(0, top)) for j in range(n)] for i in range(n)]
    if r % 5 == 0:                                  # symmetric to begin with
        c = [[c[min(i, j)][max(i, j)] for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if i != j and k not in (i, j):
                    c[i][j] = min(c[i][j], c[i][k] + c[k][j])
    if r % 2:
        c = shifted(c, [random.randint(-9, 9) for _ in range(n)])
    s, st, d = gap(c)
    need(1 <= d and (d == 1 if n == 3 else d < n - 2), "bounds for d")
    need(n == 3 or st > 1 or s == 1, "ST = 1 only if S(C(u*)) = 1")
print("random matrices:", N, "with n = 3 to 6; always 1 <= d < n - 2 for n >= 4 and d = 1 for n = 3")
print("ALL TESTS PASSED")
