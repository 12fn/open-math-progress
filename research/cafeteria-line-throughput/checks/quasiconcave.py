"""Exact checks of the statements on quasi-concavity of the throughput.

Written for the check of the extension. It does not import or copy the
referee's programs.
"""
from fractions import Fraction as F
from itertools import product


def serve(prev, k):
    row, t, last = [], prev[0], len(prev) - 1
    for j in range(last + 1):
        t = max(t + (j == k), prev[min(j + 1, last)])
        row.append(t)
    return tuple(row)


def throughput(load):
    """Solve the balance equations of the normalized departure rows."""
    M, rows = len(load), []
    for bits in product((0, 1), repeat=M - 1):
        r = [0]
        for b in bits:
            r.append(r[-1] + b)
        rows.append(tuple(x - r[-1] for x in r))
    pos, n = {r: i for i, r in enumerate(rows)}, len(rows)
    A = [[F(0)] * (n + 1) for _ in range(n)]
    mean = [F(0)] * n
    for i, r in enumerate(rows):
        A[i][i] -= 1
        for k, p in enumerate(load):
            x = serve(r, k)
            A[pos[tuple(y - x[-1] for y in x)]][i] += p
            mean[i] += p * x[-1]
    A[0] = [F(1)] * (n + 1)                  # total mass one
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c])
        A[c], A[piv] = A[piv], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for i in range(n):
            if i != c and A[i][c]:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return 1 / sum(A[i][n] * mean[i] for i in range(n))


def prop4(p, q, r, s):
    """Weber and Weiss, Proposition 4, p. 900."""
    x = p * s
    Q = (p * q + r * s + x * x * (q + r + x)
         + (x + q * r + p * r + q * s + (p * r) ** 2 + (q * s) ** 2
            + x * x * (p * r + q * s + q * r)) / (1 - x))
    return 1 / (1 - Q)


def prop2(p, q, r):
    return 1 / (1 - p * q - p * r - q * r - (p * r) ** 2)


# 1. Four stations: the middle load is worse than both ends.
P = [[F(x, 800) for x in v] for v in ((1, 750, 1, 48), (13, 749, 13, 25), (25, 748, 25, 2))]
assert all(sum(v) == 1 for v in P)
assert all(2 * b == a + c for a, b, c in zip(*P))
L = [throughput(v) for v in P]
assert L == [prop4(*v) for v in P] == [
    F(54464000000000000, 51091919681889073),
    F(429278625792000000, 402729720221200337),
    F(26841448448000000, 25179512265902417)]
assert L[1] < min(L[0], L[2])
print("Four stations:", *(f"{float(x):.7f}" for x in L), "middle value is the smallest")

# The balance equations and both printed formulas agree on more loads.
for a, b, c, d in product(range(1, 5), repeat=4):
    n = a + b + c + d
    v = [F(x, n) for x in (a, b, c, d)]
    if (a + 2 * b + 3 * c + 5 * d) % 7 == 0:
        assert throughput(v) == prop4(*v)
for a, b, c in product(range(5), repeat=3):
    if a + b + c:
        v = [F(x, a + b + c) for x in (a, b, c)]
        assert throughput(v) == prop2(*v)

# 2. Interior witness at five and six stations: pad with zeros, then mix.
for M in (5, 6):
    e = F(1, 10 ** 7)
    W = [[(1 - e) * x + e / M for x in v + [F(0)] * (M - 4)] for v in P]
    R = [throughput(v) for v in W]
    assert min(map(min, W)) > 0 and R[1] < min(R[0], R[2])
print("Five and six stations, all loads positive: the middle value is still the smallest")

# 3. Three stations: no midpoint on an exact grid violates quasi-concavity.
N = 48


def q3(p, q, r):
    return (p * q + p * r + q * r) * N * N + (p * r) ** 2


G = [(p, N - p - r, r) for p in range(N + 1) for r in range(N + 1 - p)]
V = {g: q3(*g) for g in G}
pairs = 0
for i, a in enumerate(G):
    for b in G[:i]:
        if (a[0] + b[0]) % 2 == 0 and (a[2] + b[2]) % 2 == 0:
            m = tuple((x + y) // 2 for x, y in zip(a, b))
            assert V[m] >= min(V[a], V[b])
            pairs += 1
print("Three stations:", pairs, "grid midpoints, none below both ends")

# 4. The polynomial identity in the proof for three stations. Both sides times
#    S^3 have degree at most 12 in each of u and S, so 13 x 13 points decide it.
for u, S in product(range(-20, -7), range(1, 14)):
    u, S = F(u), F(S)
    H = (u + 1) ** 2 / 4 + 2 - 2 * S
    H1 = (u + 1) - 4 * u / S
    H2 = 2 - 8 * (S * S - u * u) / S ** 3
    Q = (-2 * S ** 3 + (10 - 2 * u) * S * S - (1 - u) * (9 - u) * S
         - u * (u * u + 2 * u + 9))
    assert S ** 3 * (2 * H * H2 - H1 * H1) == 4 * (S - u) * Q
# The sign of Q on an exact grid of the region used in the proof.
for i in range(-60, 61):
    u = F(i, 60)
    top = 1 + (u + 1) ** 2 / 8
    for j in range(41):
        S = abs(u) + (top - abs(u)) * F(j, 40)
        assert -2 * S ** 3 + (10 - 2 * u) * S * S - (1 - u) * (9 - u) * S \
            - u * (u * u + 2 * u + 9) <= 0
print("Three stations: identity proved by evaluation, sign of Q as claimed on a grid")

# 5. Symmetric loads at three stations are not concave either.
Y = [prop2(x, 1 - 2 * x, x) for x in (F(1, 50), F(1, 25), F(3, 50))]
assert Y == [F(6250000, 6007499), F(390625, 361249), F(6250000, 5567419)]
assert Y[0] + Y[2] - 2 * Y[1] == F(4028394980468750, 12082429450858936169) > 0
print("Three stations, symmetric loads: second difference", Y[0] + Y[2] - 2 * Y[1])
print("QUASI-CONCAVITY OK")
