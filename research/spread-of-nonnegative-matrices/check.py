"""Checks for the page. Standard Python only, a few seconds.
Parts 1, 2, 3 and 5 are exact (integers and fractions). Part 3 is the proof of Theorem 4.
Part 4 compares floating point numbers for random matrices. It is a test, not a proof.
In every part planted errors have to be caught."""
import json
import random
from fractions import Fraction as F
from math import sqrt


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


def product(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n) if A[i][k]) for j in range(n)] for i in range(n)]


def charpoly(A):
    """Coefficients of det(x - A), leading one first (Faddeev and LeVerrier), checked with A itself."""
    n, M, c = len(A), None, [F(1)]
    for k in range(1, n + 1):
        M = [[F(i == j) for j in range(n)] for i in range(n)] if M is None else \
            [[x + (c[-1] if i == j else 0) for j, x in enumerate(r)] for i, r in enumerate(M)]
        M = product(A, M)
        c.append(-sum(M[i][i] for i in range(n)) / k)
    assert all(M[i][j] == (-c[-1] if i == j else 0) for i in range(n) for j in range(n))  # Cayley-Hamilton
    return c


def value(c, x):
    v = F(0)
    for a in c:
        v = v * x + a
    return v


def times(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


# 1. the known matrices of Drnovsek and the exact values for n = 2, ..., 5
def drnovsek(n):
    A = [[0] * n for _ in range(n)]
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if j == i + 1:
                A[i - 1][j - 1] = n - i
            elif i == j and i > 1:
                A[i - 1][j - 1] = n
            elif i > j and (i - j) % 2 == 0:
                A[i - 1][j - 1] = 2
    return A


def known(n, big, small, change=0):
    """A >= 0, a_11 = 0, one eigenvalue big, all others small. So spread/radius = (big-small)/big."""
    A = drnovsek(n)
    A[n - 1][n - 1] += change
    assert A[0][0] == 0 and min(map(min, A)) >= 0
    target = [F(1), F(-big)]
    for _ in range(n - 1):
        target = times(target, [F(1), F(-small)])
    assert charpoly(A) == target
    return F(big - small, big)


def attained(n, q):
    """1/q is not below any of the roots t of n t^2 - 2 m t + m^2 - (n-1) m, m = 1, ..., n-1."""
    t = 1 / F(q)
    assert all(n * t >= m and n * t * t - 2 * m * t + m * m - (n - 1) * m >= 0 for m in range(1, n))
    return True


for n in range(2, 13):
    assert known(n, 2 * (n - 1), n - 2) == F(n, 2 * (n - 1))
for n in range(2, 6):
    assert attained(n, F(n, 2 * (n - 1)))
    must_fail(lambda: attained(n, F(n, 2 * (n - 1)) + F(1, 1000)))
for n in range(6, 40):
    must_fail(lambda: attained(n, F(n, 2 * (n - 1))))
must_fail(lambda: known(4, 6, 2, 1))
must_fail(lambda: known(4, 6, 3))
print("1. k_2, k_3, k_4, k_5 =", ", ".join(str(F(n, 2 * (n - 1))) for n in range(2, 6)), "(exact)")


# 2. the two chains in the text: rates, eigenvalues 0 and -s
def chain(rates, s):
    n = len(rates)
    assert all(sum(r) == 0 for r in rates)
    assert all(rates[i][j] >= 0 for i in range(n) for j in range(n) if i != j)
    target = [F(1), F(0)]
    for _ in range(n - 1):
        target = times(target, [F(1), F(s)])
    assert charpoly(rates) == target
    return F(max(-rates[i][i] for i in range(n)), s)


FOUR = [[-6, 6, 0, 0], [0, -2, 2, 0], [1, 0, -2, 1], [0, 2, 0, -2]]
KINGMAN = [[-4, 4, 0], [0, -1, 1], [1, 0, -1]]
assert chain(FOUR, 4) == F(3, 2) and chain(KINGMAN, 3) == F(4, 3)
must_fail(lambda: chain(FOUR, 3))
must_fail(lambda: chain([[-7, 7, 0, 0]] + FOUR[1:], 4))
print("2. four states: rates 6, 2, 2, 2, eigenvalues 0, -4, -4, -4 (exact)")
print("   Kingman's three states: rates 4, 1, 1, eigenvalues 0, -3, -3 (exact)")


# 3. Theorem 4: exact certificates for n = 7, 8, 11
def in_disc(c, rho):
    """Schur and Cohn: all roots of c have modulus < rho."""
    n = len(c) - 1
    a = [c[i] * rho ** (n - i) for i in range(n + 1)]
    while len(a) > 1:
        if abs(a[-1]) >= abs(a[0]):
            return False
        m = len(a) - 1
        a = [a[0] * a[i] - a[-1] * a[m - i] for i in range(m)]
        a = [x / a[0] for x in a]
    return True


assert in_disc(times([F(1), F(-1, 2)], [F(1), F(0), F(9, 10)]), F(1))
assert not in_disc(times([F(1), F(-1, 2)], [F(1), F(0), F(11, 10)]), F(1))
with open("matrices.json") as f:
    DATA = json.load(f)


def certificate(n, rho, low, claim, change=None, digits=24):
    B = [[F(0)] * n for _ in range(n)]
    for i, j, x in DATA[str(n)]:
        B[i - 1][j - 1] = F(round(F(int(x), 10 ** (24 - digits))), 10 ** digits)
    if change:
        i, j, x = change
        B[i - 1][j - 1] += F(x)
    c = -B[0][0]
    assert all(B[i][j] + (c if i == j else 0) >= 0 for i in range(n) for j in range(n))
    p = charpoly(B)
    assert in_disc(p, F(rho))
    assert value(p, F(low)) < 0
    assert 2 * F(rho) / (c + F(low)) < F(claim)
    return c


CERTS = [(7, "1.00001", "0.99999", "0.5715"), (8, "1.0001", "0.99999", "0.5455"),
         (11, "1.003", "0.99999", "0.4987")]
print("3. exact certificates")
for n, rho, low, claim in CERTS:
    c = certificate(n, rho, low, claim)
    print(f"   n = {n}: c = {float(c):.6f}, k_{n} < {claim}, known example {n / 2 / (n - 1):.4f}")
    must_fail(lambda: certificate(n, "0.99998", low, claim))
    must_fail(lambda: certificate(n, rho, "1.00002", claim))
    must_fail(lambda: certificate(n, rho, low, F(claim) - F(1, 1000)))
    must_fail(lambda: certificate(n, rho, low, claim, (1, 2, "0.01")))
    must_fail(lambda: certificate(n, rho, low, claim, (1, 1, "-0.01")))
# the matrix with ten decimals that is printed in PROOF.md is good enough for k_7 < 7/12
certificate(7, "1.006", "0.999", "0.575", digits=10)
must_fail(lambda: certificate(7, "1.006", "0.999", "0.575", digits=5))
print("   n = 7 with ten decimals: k_7 < 0.575 < 7/12")
# k_n does not increase. So the three bounds are below n/(2(n-1)) for every n >= 7:
for n in range(7, 200):
    best = min(F(claim) for m, _, _, claim in CERTS if m <= n)
    assert best < F(n, 2 * (n - 1)) and (n < 11 or best < F(1, 2))


# 4. random matrices against Theorem 1 (floating point)
def roots(c):
    n = len(c) - 1
    c = [complex(x) for x in c]
    size = 1 + max(abs(x) for x in c[1:])
    z = [min(size, 3.0) * (0.4 + 0.9j) ** k for k in range(n)]
    for _ in range(600):
        step = 0
        for i in range(n):
            p, q = 0, 1
            for a in c:
                p = p * z[i] + a
            for j in range(n):
                if j != i:
                    q *= z[i] - z[j]
            z[i] -= p / q
            step = max(step, abs(p / q))
        if step < 1e-13:
            return z
    return None


def corner(n):
    return min(n / (m + sqrt(m * (n - 1) * (n - m))) for m in range(1, n))


def random_test(bound, count=1500):
    rng = random.Random(1)
    done = 0
    for _ in range(count):
        n = rng.randint(2, 7)
        A = [[F(int(1000 * rng.random() ** rng.choice((1, 4, 12))), 1000) for _ in range(n)]
             for _ in range(n)]
        A[0][0] = F(0)
        z = roots(charpoly(A))
        if z is None:
            continue
        r = max(map(abs, z))
        if r > 1e-6:
            assert max(abs(a - b) for a in z for b in z) / r > bound(n) - 1e-9
            done += 1
    return done


done = random_test(corner)
assert done > 1300
must_fail(lambda: random_test(lambda n: 1.35 * corner(n)))
for n in range(2, 2000):
    assert 2 / (2 + sqrt(2 * n)) < 2 / (1 + sqrt(n)) <= corner(n) * (1 + 1e-12)
print("4. random matrices with n <= 7: Theorem 1 holds in", done, "cases (floating point)")


# 5. Kingman's constants for N = 2, ..., 5: here also m = N is allowed
def kingman(N, half):
    t = F(half)
    assert all(N * t >= m and N * t * t - 2 * m * t + m * m - (N - 1) * m >= 0 for m in range(1, N + 1))
    return True


for N in range(2, 6):
    assert kingman(N, F(2 * (N - 1), N))
    must_fail(lambda: kingman(N, F(2 * (N - 1), N) - F(1, 1000)))
print("5. Kingman's constants for 2, 3, 4, 5 states:",
      ", ".join(str(F(4 * (N - 1), N)) for N in range(2, 6)), "(exact)")
print("ALL TESTS PASS")
