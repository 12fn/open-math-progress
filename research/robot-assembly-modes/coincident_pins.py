"""Exact test of the count for polygons whose pins may coincide.

Written by the AI session that built this page, from the statement in
audit-opus/EXTENSION.md alone. It shares no code with the referee's programs.

For every way in which n pins can coincide (every set partition of the n
positions) the program takes fixed pseudo-random pins and lengths modulo a
prime. It eliminates all moving points but the first and gets a polynomial R of
nominal degree 2^(n+1) in the first coordinate z_1. It then compares

  * the order of R at each value of z_1 where boundary points can lie,
  * the degree that is left, which is the number of assemblies with
    multiplicity,
  * the number of different values of s = D(X_1 - C_2)

with the formulas. These are tests at sample values, not a proof.

Python 3.10+, standard library only.
Usage: python3 coincident_pins.py [largest n]     (default 5, n = 6 is slower)
"""
import random
import sys
from functools import cache
from itertools import combinations
from math import isqrt

P = 2147483629
if not __debug__:
    raise SystemExit("Run without -O")
assert all(P % q for q in range(2, isqrt(P) + 1))


# Polynomials are lists of coefficients, lowest degree first.
def trim(f):
    f = f[:]
    while f and f[-1] == 0:
        f.pop()
    return f


def distinct_roots(f):
    """Number of different roots over the algebraic closure (degree < P)."""
    f = trim(f)
    a, b = f, trim([i * c % P for i, c in enumerate(f)][1:])
    while b:
        inv = pow(b[-1], -1, P)
        while len(a) >= len(b):
            q, off = a[-1] * inv % P, len(a) - len(b)
            for i, c in enumerate(b):
                a[i + off] = (a[i + off] - q * c) % P
            a = trim(a)
        a, b = b, a
    return len(f) - len(a)


def split_root(f, x):
    """(multiplicity k of the root x, f divided by (X - x)^k)"""
    k = 0
    while True:
        q, carry = [], 0
        for c in reversed(f):
            carry = (carry * x + c) % P
            q.append(carry)
        if q.pop():
            return k, f
        f, k = q[::-1], k + 1


@cache
def lagrange(d):
    """Coefficient lists of the Lagrange basis for the nodes 0, ..., d."""
    full = [1]
    for k in range(d + 1):
        full = [(u - k * v) % P for u, v in zip([0] + full, full + [0])]
    basis = []
    for k in range(d + 1):
        q, carry = [], 0
        for c in reversed(full):
            carry = (carry * k + c) % P
            q.append(carry)
        assert q.pop() == 0
        q.reverse()
        value = 0
        for c in reversed(q):
            value = (value * k + c) % P
        inv = pow(value, -1, P)
        basis.append([c * inv % P for c in q])
    return list(zip(*basis))


def interpolate(values):
    return [sum(map(int.__mul__, row, values)) % P for row in lagrange(len(values) - 1)]


def resultant(h, quadratic):
    """Homogeneous resultant of the form h (nominal degree) and a quadratic."""
    c, b, a = quadratic
    m = len(h) - 1
    if a == 0:                       # one root at infinity, the other is c/(-b)
        total, cp = 0, 1
        for i in range(m + 1):
            total = (total + h[i] * cp * pow(-b, m - i, P)) % P
            cp = cp * c % P
        return h[m] * total % P
    inv = pow(a, -1, P)
    b1, c1 = b * inv % P, c * inv % P
    u = v = 0                        # Horner: h = u + v z modulo the quadratic
    for k in reversed(h):
        u, v = (k - c1 * v) % P, (u - b1 * v) % P
    return pow(a, m, P) * (u * u - b1 * u * v + c1 * v * v) % P


class Polygon:
    def __init__(self, pattern):
        rnd = random.Random(str(pattern))
        draw = lambda: rnd.randrange(1, P)
        site = {c: (draw(), draw()) for c in sorted(set(pattern))}
        self.n = len(pattern)
        self.C = [site[c] for c in pattern]          # isotropic coordinates
        self.r = [draw() for _ in pattern]
        self.t = [draw() for _ in pattern]

    def edge_value(self, i, z, w):
        """Side i for X_i = (a_i + z, b_i + r_i/z), X_{i+1} likewise with w."""
        j = (i + 1) % self.n
        (a, b), (a2, b2) = self.C[i], self.C[j]
        return ((a - a2 + z - w) * ((b - b2) * z * w + self.r[i] * w - self.r[j] * z)
                - self.t[i] * z * w) % P

    def edge(self, i, w):
        """Side i as a quadratic in z, for a given w."""
        half = (P + 1) // 2
        f0, f1, f2 = (self.edge_value(i, z, w) for z in (0, 1, -1))
        return f0, (f1 - f2) * half % P, ((f1 + f2) * half - f0) % P

    def closure(self):
        """R(z_1), interpolated from its values at 0, ..., 2^(n+1)."""
        n, values = self.n, []
        for x in range(2 ** (n + 1) + 1):
            h = interpolate([self.edge_value(0, x, y) for y in range(3)])
            for i in range(1, n - 1):
                h = interpolate([resultant(h, self.edge(i, y))
                                 for y in range(2 ** (i + 1) + 1)])
            values.append(resultant(h, self.edge(n - 1, x)))
        return interpolate(values)


def patterns(n, start=(0,)):
    """All ways in which n pins can coincide, as lists of names 0, 1, 2, ..."""
    if len(start) == n:
        yield start
        return
    for c in range(max(start) + 2):
        yield from patterns(n, start + (c,))


def predicted(p):
    n = len(p)
    m = sum(p[i] == p[(i + 1) % n] for i in range(n))
    S = [j for j in range(n) if p[j - 1] == p[(j + 1) % n] != p[j]]
    J = [set(c) for k in range(len(S) + 1) for c in combinations(S, k)
         if not any((j + 1) % n in c for j in c)]
    length = lambda j: 2 if m == 0 and not j else 2 ** m
    corner = sum(length(j) for j in J if 0 not in j)   # z_1 = 0
    shifted = sum(length(j) for j in J if 0 in j)      # z_1 = a_n - a_1
    N = 2 ** (n + 1) - 2 ** (m + 1) * len(J) - 2 * (m == 0)
    assert N == 2 ** (n + 1) - 2 * (corner + shifted)
    # Consequences 1 and 2 of the theorem.
    two_apart = all(p[i] != p[(i + 2) % n] for i in range(n))
    assert (N == 2 ** (n + 1) - 4) == (m <= 1 and two_apart)
    assert (N == 0) == (len(set(p)) == 1)
    return corner, shifted, N


def check(p):
    n, q = len(p), Polygon(p)
    corner, shifted, N = predicted(p)
    R = q.closure()
    assert len(R) == 2 ** (n + 1) + 1 and any(R)
    h = trim(R)
    at_infinity = len(R) - len(h)
    at_zero, h = split_root(h, 0)
    assert at_zero == at_infinity == corner
    (a1, b1), (an, bn) = q.C[0], q.C[-1]
    if p[-1] == p[1] != p[0]:
        for z in ((an - a1) % P, q.r[0] * pow(bn - b1, -1, P) % P):
            k, h = split_root(h, z)
            assert k == shifted
    else:
        assert shifted == 0
    assert len(h) - 1 == N, (p, len(h) - 1, N)
    if N == 0 or p[0] == p[1]:       # nothing left, or s = r_1 for every assembly
        return N, False
    # s = A B + r_1 + B z + A r_1 / z, a function of z = z_1.
    A, B = (a1 - q.C[1][0]) % P, (b1 - q.C[1][1]) % P
    E = interpolate([resultant(h, (A * q.r[0] % P, (A * B + q.r[0] - S) % P, B))
                     for S in range(N + 1)])
    assert E[-1]
    if len(set(p[1:])) == 1:
        want = N // 4
    elif len(set(p)) == 2:           # two pin places always lie on one line
        want = N // 2
    else:
        want = N
    assert distinct_roots(E) == want, (p, distinct_roots(E), want)
    return N, want == N


def main(largest):
    total = 0
    for n in range(3, largest + 1):
        results = [check(p) for p in patterns(n)]
        full = sum(N == 2 ** (n + 1) - 4 for N, _ in results)
        simple = sum(separated for _, separated in results)
        print(f"n = {n}: {len(results)} patterns agree, {full} with the full count "
              f"{2 ** (n + 1) - 4}, {simple} with all assemblies told apart by s", flush=True)
        total += len(results)
    print("PASS", total, "patterns")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
