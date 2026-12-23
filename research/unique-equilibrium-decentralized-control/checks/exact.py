"""Exact checks (fractions only).   python3 exact.py [--altered rosen|convex]"""
import random
import sys
from fractions import Fraction as F

altered = None
if len(sys.argv) == 3 and sys.argv[1] == "--altered" and sys.argv[2] in ("rosen", "convex"):
    altered = sys.argv[2]
elif len(sys.argv) != 1:
    print("usage: python3 exact.py [--altered rosen|convex]", file=sys.stderr)
    sys.exit(64)


def det(m):
    m = [row[:] for row in m]
    n, d = len(m), F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            d = -d
        d *= m[c][c]
        for r in range(c + 1, n):
            q = m[r][c] / m[c][c]
            for j in range(c, n):
                m[r][j] -= q * m[c][j]
    return d


def minor(m, i):
    return [[x for j, x in enumerate(r) if j != i] for a, r in enumerate(m) if a != i]


def kminus(A, k):
    n = len(k)
    return [[(k[i] if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)]


def inverse(m):
    n = len(m)
    a = [[F(x) for x in r] + [F(i == j) for j in range(n)] for i, r in enumerate(m)]
    for c in range(n):
        p = next(r for r in range(c, n) if a[r][c] != 0)
        a[c], a[p] = a[p], a[c]
        a[c] = [x / a[c][c] for x in a[c]]
        for r in range(n):
            if r != c:
                a[r] = [x - a[r][c] * y for x, y in zip(a[r], a[c])]
    return [r[n:] for r in a]


def cost(A, rho, k, i):                      # formula (1), by a matrix inverse
    return (1 + rho[i] * k[i] ** 2) / 2 * inverse(kminus(A, k))[i][i]


def exp_phi(A, rho, k):                      # e^Phi, a rational number
    p = F(1)
    for r, x in zip(rho, k):
        p *= 1 + r * x * x
    return p / det(kminus(A, k))


A2 = [[F(-2), F(1)], [F(1), F(-2)]]

# ---- 1. worked example: penalties 3/13, gains in [0,2], equilibrium (1,1)
rho, one = [F(3, 13)] * 2, [F(1), F(1)]
assert cost(A2, rho, one, 0) == cost(A2, rho, one, 1) == F(3, 13)
assert cost(A2, rho, [F(0), F(0)], 0) == F(1, 3)
assert cost(A2, rho, [F(1, 2), F(1)], 0) == F(165, 676)
assert cost(A2, rho, [F(3, 2), F(1)], 0) == F(237, 988)
s = det(kminus(A2, [F(0), F(1)])) / 3        # det(K-A) = 3 (k_1 + s) when k_2 = 1
assert s == F(5, 3)
# the derivative of Phi in k_1 has the sign of rho k^2 + 2 rho s k - 1: zero at k = 1, increasing in k >= 0
assert rho[0] + 2 * rho[0] * s - 1 == 0
assert 4 * rho[0] <= 1                       # b_i = min(2, rho^(-1/2)) = 2, so (1,1) lies in B' = [0,2]^2
print("worked example: gains (1,1) are the equilibrium, cost 3/13; no control costs 1/3")


# ---- 2. Rosen's condition fails: second derivatives by exact arithmetic with e1^2 = e2^2 = 0
class H:                                     # a + b e1 + c e2 + d e1 e2
    def __init__(self, a, b=0, c=0, d=0):
        self.v = (F(a), F(b), F(c), F(d))

    def __add__(self, o):
        o = o if isinstance(o, H) else H(o)
        return H(*[x + y for x, y in zip(self.v, o.v)])
    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, H) else H(o)
        a, b, c, d = self.v
        e, f, g, h = o.v
        return H(a * e, a * f + b * e, a * g + c * e, a * h + d * e + b * g + c * f)
    __rmul__ = __mul__

    def inv(self):
        a, b, c, d = self.v
        return H(1 / a, -b / a**2, -c / a**2, 2 * b * c / a**3 - d / a**2)


def J2(i, k, rho):                           # two players, A2, written out
    p, q = k[0] + 2, k[1] + 2
    return (1 + rho[i] * k[i] * k[i]) * F(1, 2) * [q, p][i] * (p * q + (-1)).inv()


def second(i, j, k, rho):                    # d^2 J_i / dk_i dk_j
    z = [H(x) for x in k]
    z[i] = z[i] + H(0, 1)
    z[j] = z[j] + H(0, 0, 1)
    return J2(i, z, rho).v[3]


rho, k = [F(1000), F(0)], [F(5), F(0)]
assert J2(0, [H(x) for x in k], rho).v[0] == cost(A2, rho, k, 0)
G = [[second(i, j, k, rho) for j in range(2)] for i in range(2)]
assert G == [[F(18008, 2197), F(-14998, 2197)], [F(7, 2197), F(343, 2197)]]
D = 4 * G[0][0] * G[1][1] - (G[0][1] + G[1][0]) ** 2
assert D == F(-200023105, 4826809)
print("Rosen's condition at k = (5,0), penalties (1000,0): det(G + G^T) =", D)
if altered == "rosen" and not D > 0:
    print("FAIL: Rosen's condition does not always hold under strict diagonal dominance")
    sys.exit(1)


def second_matrix(A, rho, k):                # all second derivatives, by the closed form of proof.md, section 3
    n, P = len(k), inverse(kminus(A, k))
    s = [1 / P[i][i] - k[i] for i in range(n)]
    return [[P[i][i] ** 3 * (1 + rho[i] * s[i] ** 2) if i == j
             else P[i][i] * P[i][j] ** 2 * (1 - rho[i] * k[i] * s[i]) for j in range(n)] for i in range(n)]


assert second_matrix(A2, rho, k) == G        # the closed form agrees with the derivatives above
# six players: the condition also fails when no gain is above rho_i^(-1/2)
A6 = [[F(-5001) if i == j else F(1000) for j in range(6)] for i in range(6)]
assert all(-A6[i][i] > sum(abs(A6[i][j]) for j in range(6) if j != i) for i in range(6))
rho6, k6, x6 = [F(0)] + [F(1)] * 5, [F(100)] + [F(1)] * 5, [200] + [1] * 5
assert all(r * t * t <= 1 for r, t in zip(rho6, k6))
G6 = second_matrix(A6, rho6, k6)
q6 = sum(x6[i] * (G6[i][j] + G6[j][i]) * x6[j] for i in range(6) for j in range(6))
assert F(-1067, 100000) < q6 < F(-1065, 100000)
print("six players, only useful gains: x^T (G + G^T) x =", round(float(q6), 5), "< 0")

# ---- 3. Phi is not convex on the whole box: d^2 Phi / dk_1^2 at the same point
m11 = inverse(kminus(A2, k))[0][0]
curv = 2 * rho[0] * (1 - rho[0] * 25) / (1 + rho[0] * 25) ** 2 + m11**2
assert curv < 0
print("second derivative of Phi in k_1 at the same point:", curv, "< 0")
if altered == "convex" and not curv >= 0:
    print("FAIL: Phi is not convex on the whole gain box")
    sys.exit(1)

# ---- 4. identity (2): if only k_i changes, J_i and e^Phi change by the same factor
rng = random.Random(1)
games = 0
for _ in range(200):
    n = rng.randint(1, 5)
    B = [[F(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)]
    A = [[-sum(B[i][t] * B[j][t] for t in range(n)) - F(i == j, 7) for j in range(n)] for i in range(n)]
    rho = [F(rng.randint(0, 9), rng.randint(1, 9)) for _ in range(n)]
    k = [F(rng.randint(0, 20), rng.randint(1, 9)) for _ in range(n)]
    for i in range(n):
        k2 = k[:]
        k2[i] += F(rng.randint(1, 9), 5)
        assert cost(A, rho, k, i) / cost(A, rho, k2, i) == exp_phi(A, rho, k) / exp_phi(A, rho, k2)
        # sign of the derivative of Phi, and s_i > 0
        M = kminus(A, k)
        M[i][i] = -A[i][i]
        s = det(M) / det(minor(M, i)) if n > 1 else M[0][0]
        assert s > 0
        d = 2 * rho[i] * k[i] / (1 + rho[i] * k[i] ** 2) - inverse(kminus(A, k))[i][i]
        q = rho[i] * k[i] ** 2 + 2 * rho[i] * s * k[i] - 1
        assert (d > 0) == (q > 0) and (d < 0) == (q < 0)
        assert not (rho[i] * k[i] ** 2 >= 1) or q > 0
    games += 1
assert games == 200
print("costs and Phi move together: 200 random games, exact")

# ---- 5. indefinite A = [[-1, sqrt 2], [sqrt 2, -1]], penalties 10: three equilibria.
# With s_1 = 1 - 2/(1+k_2) and s_2 = 1 - 2/(1+k_1), k is an equilibrium of the full stabilising set if and only if
# 10 k_i^2 + 20 s_i k_i - 1 = 0 for i = 1, 2, since J_i = (1+10k_i^2)/(2(k_i+s_i)) has one critical point with k_i+s_i > 0, k_i > 0.


def k1_from(k2):                             # solves the equation of player 2 for k_1
    s2 = (1 - 10 * k2 * k2) / (20 * k2)
    return 2 / (1 - s2) - 1


def f(k2):                                   # the equation of player 1
    k1 = k1_from(k2)
    return 10 * k1 * k1 + 20 * (1 - 2 / (1 + k2)) * k1 - 1


found = []
for lo, hi in ((F(1811, 10000), F(1813, 10000)), (F(6235, 10000), F(6245, 10000)), (F(14551, 10000), F(14553, 10000))):
    assert f(lo) * f(hi) < 0                 # f is continuous on [lo, hi]: the only poles are k_2 = 0 and s_2 = 1
    assert (1 - 10 * lo * lo) / (20 * lo) < 1  # s_2 decreases in k_2, so s_2 < 1 on the whole interval
    a, b = k1_from(hi), k1_from(lo)          # k_1 decreases in k_2
    assert 0 < a <= b and (1 + a) * (1 + lo) > 2
    found.append((round(float((a + b) / 2), 3), round(float((lo + hi) / 2), 4)))
assert found[0][0] > 1.4 and found[2][0] < 0.19 and abs(found[1][0] - found[1][1]) < 0.002
print("indefinite example: three equilibria (k1, k2) near", found)

# ---- 6. the same matrix and penalties, both gains in [1/2, 3/4]: every choice is stabilising, three equilibria.
# For a fixed gain of the other player, the slope of J_i has the sign of 10k^2 + 20sk - 1.  This is convex in k.
half, most = F(1, 2), F(3, 4)
assert (1 + half) ** 2 > 2
s1, s2 = 1 - 2 / (1 + most), 1 - 2 / (1 + half)
assert (s1, s2) == (F(-1, 7), F(-1, 3))
assert 10 * half**2 + 20 * s1 * half - 1 == F(1, 14) and 20 * half + 20 * s1 > 0   # rising: player 1 stays at 1/2
assert 10 * most**2 + 20 * s2 * most - 1 == F(-3, 8) and 20 * half + 20 * s2 > 0   # negative up to 3/4: player 2 stays there
lo, hi = F(6235, 10000), F(6245, 10000)      # k_1 = k_2 = k: one sign change of 10k^2 + 20(1 - 2/(1+k))k - 1
assert half < lo < hi < most
assert [(10 * t * t + 20 * (1 - 2 / (1 + t)) * t - 1 > 0) for t in (lo, hi)] == [False, True]
assert 20 * half + 20 * (1 - 2 / (1 + half)) > 0   # so at the zero the slope changes from minus to plus: a minimum
print("box [1/2, 3/4]^2: equilibria (1/2, 3/4), (3/4, 1/2) and one near (0.624, 0.624)")
print("exact.py: all assertions hold")
