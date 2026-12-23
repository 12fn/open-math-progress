"""Illustration in floating point: best replies in turn, from many starts, always end at the same gains."""
import math
import random
import sys

if len(sys.argv) != 1:
    print("usage: python3 random_games.py", file=sys.stderr)
    sys.exit(64)


def inverse(m):
    n = len(m)
    a = [r[:] + [float(i == j) for j in range(n)] for i, r in enumerate(m)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(a[r][c]))
        a[c], a[p] = a[p], a[c]
        q = a[c][c]
        a[c] = [x / q for x in a[c]]
        for r in range(n):
            if r != c and a[r][c]:
                q = a[r][c]
                a[r] = [x - q * y for x, y in zip(a[r], a[c])]
    return [r[n:] for r in a]


def kminus(A, k):
    n = len(k)
    return [[(k[i] if i == j else 0.0) - A[i][j] for j in range(n)] for i in range(n)]


def reply(A, rho, cap, k, i):
    if rho[i] == 0:
        return cap[i]
    s = 1 / inverse(kminus(A, k))[i][i] - k[i]
    return min(cap[i], (1 / rho[i]) / (s + math.sqrt(s * s + 1 / rho[i])))


def cost(A, rho, k, i):
    return (1 + rho[i] * k[i] ** 2) / 2 * inverse(kminus(A, k))[i][i]


rng = random.Random(2)
worst = 0.0
not_dominant = at_cap = 0
for game in range(150):
    n = rng.randint(2, 5)
    B = [[rng.gauss(0, 1) for _ in range(n)] for _ in range(n)]
    e = 10 ** rng.uniform(-3, 0)
    A = [[-sum(B[i][t] * B[j][t] for t in range(n)) - e * (i == j) for j in range(n)] for i in range(n)]
    not_dominant += any(-2 * A[i][i] <= sum(map(abs, A[i])) for i in range(n))
    rho = [0.0 if rng.random() < 0.15 else 10 ** rng.uniform(-3, 2) for _ in range(n)]
    cap = [10 ** rng.uniform(-1, 1.5) for _ in range(n)]
    ends = []
    for start in range(8):
        k = [0.0] * n if start == 0 else cap[:] if start == 1 else [rng.random() * c for c in cap]
        for _ in range(5000):
            old = k[:]
            for i in range(n):
                k[i] = reply(A, rho, cap, k, i)
            if max(abs(x - y) / c for x, y, c in zip(k, old, cap)) < 1e-14:
                break
        else:
            raise AssertionError("no convergence")
        ends.append(k)
    worst = max(worst, max(abs(x - y) / c for k in ends for x, y, c in zip(k, ends[0], cap)))
    k = ends[0]
    at_cap += any(x == c for x, c in zip(k, cap))
    for i in range(n):                       # compare with a grid straight from the cost
        best = cost(A, rho, k, i)
        for t in range(41):
            q = k[:]
            q[i] = cap[i] * t / 40
            assert cost(A, rho, q, i) >= best * (1 - 1e-9)
assert worst < 1e-10
assert not_dominant >= 50 and at_cap >= 50
print(f"150 random games, 8 starts each: one end point per game, spread {worst:.0e} of the gain range")
print(f"  {not_dominant} of them not diagonally dominant, {at_cap} with a player at its upper limit")
