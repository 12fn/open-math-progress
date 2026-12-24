"""Tests for the paper. Exact arithmetic, fixed random seed, standard library only.

Validity of At is tested straight from H = W A X, seen as a linear system for W^-1 and X. The proof of the paper goes
another way (left kernel, matroid union), so the two can be compared. Random numbers modulo 2^61 - 1 play the role of a
matrix H with a density. "Valid" found this way is certain for almost every real or complex H, because a determinant that
is not zero modulo the prime is not the zero polynomial. "Not valid" is only a test. The lines "planted" change something
on purpose. The test has to notice it.
"""
import os
import random
import sys
from fractions import Fraction as Fr
from itertools import combinations, permutations
from math import gcd

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from wax import PRIME, combining, criterion, decompose, euclid_matrix, mul, product, rank, solutions  # noqa: E402

rng = random.Random(20261223)
errors = 0


def report(name, ok, note=""):
    global errors
    errors += not ok
    print(f"{'ok  ' if ok else 'FAIL'} {name}{': ' + note if note else ''}")


def planted(name, caught):
    report("planted: " + name, bool(caught), "noticed" if caught else "NOT NOTICED")


def random_H(MP, L, K):
    return [[[rng.randrange(PRIME) for _ in range(K)] for _ in range(L)] for _ in range(MP)]


def valid(At, L, K):
    """Decompose a random H and multiply out again."""
    H = random_H(len(At), L, K)
    d = decompose(At, H, rng)
    if d is None:
        return False
    if product(At, *d) != H:
        raise SystemExit("CHECKS FAILED: W A X is not H")
    return True


def good_alpha(MP, TP):
    """1, 2, 3, ... constant on blocks of TP - 1 rows, as in Proposition 4 of the source; all 1 if Phi <= TP - 1."""
    return [1 + i // max(TP - 1, 1) for i in range(MP - TP)]


# 1. the matrices of Algorithm 1
def recursion(q, p):
    if q == 0 or p == 0:
        return [[] for _ in range(q)]
    if q >= p:
        unit = [[int(i == j) for j in range(p)] for i in range(p)]
        return unit * (q // p) + recursion(q % p, p)
    rest = recursion(q, p % q)
    return [[int(i == j) for j in range(q)] * (p // q) + rest[i] for i in range(q)]


def quotients(a, b):
    out = []
    while b:
        out.append(a // b)
        a, b = b, a % b
    return out


def fraction(qs):
    x = Fr(qs[-1])
    for q in reversed(qs[:-1]):
        x = q + 1 / x
    return x


def transpose(m):
    return [list(r) for r in zip(*m)]


ok = all(euclid_matrix(q, p) == recursion(q, p) == transpose(euclid_matrix(p, q))
         and sum(map(sum, euclid_matrix(q, p))) == p + q - gcd(p, q) and fraction(quotients(p, q)) == Fr(p, q)
         for p in range(1, 25) for q in range(1, 25))
report("matrix of Algorithm 1 = recursion, its transpose, number of ones, continued fraction (all sizes to 24)", ok)
fig2 = [[1, 0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 1, 1, 1]]
report("Figure 2 of the source (M_P, T_P) = (12, 9)", euclid_matrix(3, 8) == fig2, f"{sum(map(sum, fig2))} ones")
planted("number of ones as printed in the source, Phi - gcd", sum(map(sum, fig2)) != 3 - gcd(8, 3))

# 2. Theorem 2: valid exactly when L (M_P - 1) >= K Phi
cases = [(MP, TP, L, K) for MP in range(2, 9) for TP in range(1, MP) for K in range(1, 7) for L in range(1, K + 1)]
result = {c: valid(combining(c[0], c[1], good_alpha(*c[:2])), c[2], c[3]) for c in cases}


def disagree(rule):
    return sum(result[c] != rule(*c) for c in cases)


report("Theorem 2, all M_P <= 8, L <= K <= 6", disagree(lambda m, t, l, k: l * (m - 1) >= k * (m - t)) == 0,
       f"{len(cases)} cases, {sum(result.values())} valid, each time W A X = H was multiplied out")
planted("M_P in place of M_P - 1 in the bound", disagree(lambda m, t, l, k: l * m >= k * (m - t)))
planted("a strict inequality in the bound", disagree(lambda m, t, l, k: l * (m - 1) > k * (m - t)))
planted("Q_tot read literally when T_P - 1 < Phi",
        disagree(lambda m, t, l, k: t == 1 and l == k or t > 1 and l * (1 + Fr(max(t - 1, m - t), min(t - 1, m - t))) >= k))
planted("the case (4,2,1,2) of the paper", not result[4, 2, 1, 2])
big = [(9, 6, 3, 8), (6, 3, 3, 5), (12, 9, 3, 11), (11, 4, 7, 10)]
report("larger cases on the border, and L one lower",
       all(valid(combining(m, t, good_alpha(m, t)), l, k) and not valid(combining(m, t, good_alpha(m, t)), l - 1, k)
           for m, t, l, k in big), " ".join(map(str, big)))

# 3. condition (R) on the first column
ok = count = 0
for MP, TP, L, K in [(4, 2, 2, 3), (5, 2, 3, 4), (6, 3, 3, 5), (7, 3, 2, 3), (8, 3, 5, 7), (5, 3, 1, 2), (7, 4, 1, 2)]:
    p, q = TP - 1, MP - TP
    top = q // p * p
    for _ in range(12):
        a = [rng.randrange(4) for _ in range(q)]
        R = all(a[:top]) and all(a[i] != a[k] for i in range(top) for k in range(i) if (i - k) % p == 0)
        ok += valid(combining(MP, TP, a), L, K) == R
        count += 1
report("condition (R), Phi >= T_P - 1, on the border", ok == count, f"{count} first columns, valid exactly when (R) holds")
got = {a: (valid(combining(9, 6, a), 3, 8), criterion(combining(9, 6, a), 3, 8)) for a in [(1, 1, 1), (1, 1, 0), (0, 1, 1), (1, 0, 1)]}
report("(M_P,T_P,L,K) = (9,6,3,8): alpha (1,1,1) and (1,1,0) valid, (0,1,1) and (1,0,1) not",
       list(got.values()) == [(True, True), (True, True), (False, False), (False, False)])

# 4. Theorem 1 for random At
agree, yes, shifted = 0, 0, 0
for _ in range(900):
    MP, K = rng.randint(2, 6), rng.randint(1, 5)
    TP, L = rng.randint(1, MP), rng.randint(1, K)
    At = [[rng.randint(-1, 1) for _ in range(TP)] for _ in range(MP)]
    v = valid(At, L, K)
    yes += v
    agree += v == criterion(At, L, K)
    shifted += v != criterion(At, L, K, shift=0)
report("Theorem 1, criterion (C) against the direct test", agree == 900, f"900 random matrices At, {yes} valid")
planted("|C| in place of |C| - 1 in (C)", shifted)
ok = all(valid([[rng.randrange(PRIME) for _ in range(TP)] for _ in range(MP)], L, K) == (L * (MP - 1) >= K * (MP - TP))
         for MP, TP, L, K in cases if MP <= 6 and K <= 4)
report("a dense random At reaches the same bound and no better one", ok)
report("(M_P,T_P,K) = (4,2,5): L = 3 is not enough, L = 4 is",
       not valid(combining(4, 2, [1, 2]), 3, 5) and valid(combining(4, 2, [1, 2]), 4, 5))

# 5. Lemma 3
bad = bad_planted = 0
for _ in range(120):
    n, q, K = rng.randint(2, 5), rng.randint(1, 3), rng.randint(1, 4)
    L = rng.randint(1, K)
    b = [[rng.randint(-1, 1) for _ in range(q)] for _ in range(n)]
    H = random_H(n, L, K)
    for s in range(1, n + 1):
        for Z in combinations(range(n), s):
            r = rank([[x * y for x in h for y in b[m]] for m in Z for h in H[m]])
            subsets = [F for t in range(s + 1) for F in combinations(Z, t)]
            bad += r != min(K * rank([b[m] for m in F]) + L * (s - len(F)) for F in subsets)
            bad_planted += r != min(K * rank([b[m] for m in F]) + L * (s - len(F)) for F in (subsets[0], subsets[-1]))
report("Lemma 3, rank formula for every set Z", bad == 0, "120 random families")
planted("only F = empty set and F = Z in the minimum", bad_planted)


# 6. the matrix with all minors nonzero and without a decomposition
def det(m):
    out = 0
    for s in permutations(range(len(m))):
        x = 1
        for i, j in enumerate(s):
            x *= m[i][j] * (-1) ** sum(s[k] > j for k in range(i))
        out += x
    return out


def minors(H):
    rows = [r for b in H for r in b]
    return [det([[rows[i][j] for j in c] for i in r]) for k in (1, 2, 3)
            for r in combinations(range(len(rows)), k) for c in combinations(range(3), k)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


At = combining(4, 2, [1, 2])
report("matrix At of the example", At == [[1, 0], [0, 1], [1, 1], [2, 1]])
H = [[[3, 7, 4], [1, -5, 1]], [[3, 4, 7], [1, -2, -2]], [[5, 3, 1], [-1, -1, 4]], [[2, 6, 7], [4, 6, 3]]]
n = [(27, 1, -22), (6, 13, -10), (13, -21, -2), (-12, 11, -6)]
o = (4, 2, 5)
ms = minors(H)
report("all minors of the 8 x 3 matrix are nonzero", len(ms) == 164 and all(ms), f"{len(ms)} minors, smallest absolute value {min(map(abs, ms))}")
report("its hand proof: common row sum o, kernels n_m, 69 n_3 = 59 n_1 - 116 n_2, o.n_4 = -56",
       all([x + y for x, y in zip(*H[m])] == list(o) for m in range(3))
       and all(dot(r, n[m]) == 0 for m in range(4) for r in H[m])
       and all(69 * z == 59 * x - 116 * y for x, y, z in zip(*n[:3])) and dot(o, n[3]) == -56)


def panel_ranks(H):
    """For each m the dimension of the space of all possible rows v_m of W_m^-1. Exact, over the rational numbers."""
    s = solutions(At, H, None)
    return [rank([v[2 * m:2 * m + 2] for v in s], None) for m in range(4)]


report("it has no decomposition, exactly over the rational numbers", min(panel_ranks(H)) < 2, f"possible rows of W_m^-1 have dimensions {panel_ranks(H)}, needed are 2, 2, 2, 2")
near = [[r[:] for r in b] for b in H]
near[2][0][0] = 6
planted("one entry of this matrix changed (5 to 6): now it has one", panel_ranks(near) == [2, 2, 2, 2])

# 7. the example by hand
H = [[[0, 1, 0], [0, 0, 1]], [[1, 0, 0], [0, 0, 1]], [[1, 0, 0], [0, 1, 0]], [[1, 0, -1], [0, 1, -1]]]
V = [[[1, 0], [0, 1]], [[-2, 0], [-1, -1]], [[-2, 1], [-1, 0]], [[-2, 2], [-1, 0]]]
Y = [[[0, 1, 0], [0, 0, 1]], [[-2, 0, 0], [-1, 0, -1]], [[-2, 1, 0], [-1, 0, 0]], [[-2, 2, 0], [-1, 0, 1]]]


def example(H, V):
    return (all(mul(V[m], H[m], None) == Y[m] and det(V[m]) for m in range(4))
            and all(Y[m] == [[At[m][0] * x + At[m][1] * y for x, y in zip(r, s)] for r, s in zip(Y[0], Y[1])] for m in range(4)))


report("the example by hand: V_m H_m = Y_m, Y_3 = Y_1 + Y_2, Y_4 = 2 Y_1 + Y_2, all V_m invertible", example(H, V))
V[3][0][1] = 3
planted("one entry of V_4 changed", not example(H, V))

# 8. hard boundaries
bad = bad_planted = count = 0
for m, t, P in [(3, 2, 2), (4, 2, 2), (4, 3, 2), (5, 3, 2), (3, 2, 3)]:
    A0 = combining(m, t, good_alpha(m, t))
    At = [[0] * t * i + r + [0] * t * (P - 1 - i) for i in range(P) for r in A0]
    for K in range(1, 8):
        for L in range(1, K + 1):
            v = valid(At, L, K)
            count += 1
            bad += v != (L * (m * P - P) >= K * (m - t) * P)
            bad_planted += v != (L * (m * P - 1) >= K * (m - t) * P)
report("P equal blocks: valid exactly when L >= K (M_P - T_P)/(M_P - P)", bad == 0, f"{count} cases")
planted("M_P - 1 in place of M_P - P", bad_planted)
bad = bad_planted = count = 0
for sizes in [((3, 2), (2, 1)), ((3, 2), (5, 3)), ((4, 2), (3, 2), (1, 1)), ((5, 2), (4, 3))]:
    MP, TP = (sum(s[i] for s in sizes) for i in (0, 1))
    At, left = [], 0
    for m, t in sizes:
        At += [[0] * left + r + [0] * (TP - left - t) for r in combining(m, t, good_alpha(m, t))]
        left += t
    for K in range(1, 7):
        for L in range(1, K + 1):
            v = valid(At, L, K)
            summed = L * (MP - len(sizes)) >= K * (MP - TP)
            count += 1
            bad += v != all(L * (m - 1) >= K * (m - t) for m, t in sizes) or v and not summed
            bad_planted += v != summed
report("unequal blocks: valid exactly when every block is, and then the same bound holds", bad == 0, f"{count} cases")
planted("the bound K (M_P - T_P)/(M_P - P) taken as sufficient for unequal blocks", bad_planted)

print("ALL TESTS PASS" if errors == 0 else f"{errors} ERRORS")
sys.exit(errors > 0)
