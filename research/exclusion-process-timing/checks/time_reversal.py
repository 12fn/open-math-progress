"""Tests for section 9 of proof.md (they are not part of the proofs).
1. Counts: for random orders of attempts the number of entry-to-exit paths is the same after reversal, and N-L <= M <= N.
2. Currents: a random schedule and its time reversal have the same current (rigorous enclosures that overlap, width < 1e-40).
3. (J_per - J_av)/T^2 has no term of first order in T.
4. The matrix H_kl = g_k (iw-A)^-1 Q_l pi is symmetric in its real AND its imaginary part, in exact fractions."""
import random
import sys
from fractions import Fraction as F
if not __debug__: raise SystemExit("do not run with -O: it switches the checks off")
if len(sys.argv) > 1: raise SystemExit("unknown argument")
from nonneg_bounds import current_bounds, means, moves, solve_exact, steady_current

rng = random.Random(20261224)

def process(L, word):
    """(entries, exits) of the process started empty; word = bonds in the order of their attempts"""
    n = [0] * (L + 2); n[0] = 1; N = M = 0
    for k in word:
        if (k == 0 or n[k]) and (k == L or not n[k + 1]):
            if k: n[k] = 0
            if k < L: n[k + 1] = 1
            N += k == 0; M += k == L
    return N, M

def paths(L, word):
    """largest number of disjoint paths from an entry attempt to an exit attempt, by augmenting paths.
    Vertices: attempts. An attempt of bond k starts/ends a stretch of the time line of site k+1 / k. Unit capacities."""
    # nodes: per site line, the points between consecutive attempts that touch it
    seg = [[0] for _ in range(L + 2)]; cap = {}; adj = {}; count = 0
    def edge(a, b):
        cap[a, b] = cap.get((a, b), 0) + 1; cap.setdefault((b, a), 0); adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    for t, k in enumerate(word, 1):
        for site in (k, k + 1):
            if 1 <= site <= L: edge((site, seg[site][-1]), (site, t)); seg[site].append(t)
        edge("s" if k == 0 else (k, t), "z" if k == L else (k + 1, t))
    while True:
        seen = {"s": None}; stack = ["s"]
        while stack and "z" not in seen:
            u = stack.pop()
            for v in adj.get(u, ()):
                if v not in seen and cap[u, v] > 0: seen[v] = u; stack.append(v)
        if "z" not in seen: return count
        v = "z"
        while seen[v] is not None: u = seen[v]; cap[u, v] -= 1; cap[v, u] += 1; v = u
        count += 1

n1 = 0
for L in range(1, 6):
    for _ in range(200):
        w = [rng.randrange(L + 1) for _ in range(rng.randrange(5, 45))]
        N, exits = process(L, w); M = paths(L, w); back = [L - k for k in reversed(w)]
        assert N - L <= M <= N, "N-L <= M <= N"
        assert exits <= M == paths(L, back), "reversal of paths"
        n1 += 1
assert n1 == 1000

n2 = 0; largest = F(0); shifted = 0
for L in (1, 2, 3, 4):
    for _ in range(6 if L < 4 else 3):
        p = [(tuple(F(rng.randrange(1, 60), 10) for _ in range(L + 1)), F(rng.randrange(1, 30), 10)) for _ in range(3)]
        a, b = current_bounds(p); c, d = current_bounds(p[::-1]); J = steady_current(means(p))
        assert b - a < F(1, 10**40) and d - c < F(1, 10**40) and max(a, c) <= min(b, d), "same current after time reversal"
        largest = max(largest, abs(a / J - 1)); n2 += 1
        if L == 3:                                              # the test can fail: reversing one bond only changes the current
            q = [((x[0][0],) + y[0][1:], F(1)) for x, y in zip(p[::-1], p)]; e, f = current_bounds(q)
            a, b = current_bounds([(x[0], F(1)) for x in p]); assert f < a or e > b, "partial reversal"; shifted += 1
assert n2 == 21 and shifted == 6 and largest > F(1, 20); print("reversal: %d schedules, largest gain or loss %.3f" % (n2, largest))

shape = [((F(2), F(9), F(1, 5), F(3)), 1), ((F(1, 3), F(20), F(2), F(1)), 2), ((F(1), F(3), F(4), F(2)), 1)]
mean = means([(r, F(t)) for r, t in shape]); J = steady_current(mean); q = []
for T in (F(1, 50), F(1, 100), F(1, 200)):
    lo, hi = current_bounds([(r, t * T / 4) for r, t in shape]); assert hi - lo < F(1, 10**40); q.append((lo - J) / T**2)
d1, d2 = q[0] - q[1], q[1] - q[2]; print("(J_per-J_av)/T^2:", " ".join("%.10f" % x for x in q), " ratio of differences %.5f" % (d1 / d2))
assert abs(q[2]) > F(1, 1000) and F(399, 100) < d1 / d2 < F(401, 100), "only even powers"      # an odd term would give 2

def matmul(X, Y): return [[sum(a * b for a, b in zip(r, c) if a) for c in zip(*Y)] for r in X]
n4 = nonzero = 0
for L in (2, 3):
    for _ in range(3):
        n = 1 << L; r = [F(rng.randrange(1, 30), rng.randrange(1, 9)) for _ in range(L + 1)]; w = F(rng.randrange(1, 20), 3)
        Q = [[[F(0)] * n for _ in range(n)] for _ in range(L + 1)]
        for s, u, k in moves(L): Q[k][u][s] += 1; Q[k][s][s] -= 1
        A = [[sum(r[k] * Q[k][i][j] for k in range(L + 1)) for j in range(n)] for i in range(n)]
        pi = solve_exact(A[:-1] + [[F(1)] * n], [F(0)] * (n - 1) + [F(1)]); J = steady_current(r)
        e = [F(1 - (s & 1)) for s in range(n)]
        # h A + r_0 e = J*(1,...,1), normalised by h_0 = 0 (one equation is redundant)
        At = [[A[i][j] for i in range(n)] for j in range(n)]
        h = solve_exact(At[1:] + [[F(int(i == 0)) for i in range(n)]], [J - r[0] * e[j] for j in range(1, n)] + [F(0)])
        assert all(sum(h[i] * A[i][j] for i in range(n)) + r[0] * e[j] == J for j in range(n))
        g = [[sum(h[i] * Q[k][i][j] for i in range(n)) + (e[j] if k == 0 else 0) for j in range(n)] for k in range(L + 1)]
        A2 = matmul(A, A); B = [[A2[i][j] + (w * w if i == j else 0) for j in range(n)] for i in range(n)]
        re = [[F(0)] * (L + 1) for _ in range(L + 1)]; im = [row[:] for row in re]
        for l in range(L + 1):
            src = [sum(a * b for a, b in zip(row, pi)) for row in Q[l]]
            y = solve_exact(B, src)                             # (iw-A)^-1 = -(A+iw)(w^2+A^2)^-1
            Ay = [sum(a * b for a, b in zip(row, y)) for row in A]
            for k in range(L + 1):
                re[k][l] = -sum(a * b for a, b in zip(g[k], Ay)); im[k][l] = -w * sum(a * b for a, b in zip(g[k], y))
        for k in range(L + 1):
            for l in range(k):
                assert re[k][l] == re[l][k] and im[k][l] == im[l][k], "H symmetric"
                n4 += 1; nonzero += im[k][l] != 0 and re[k][l] != 0
assert n4 == 3 * (3 + 6) and nonzero > 20; print("H symmetric: %d pairs, %d with both parts nonzero" % (n4, nonzero))
print("CHECK PASSED")
