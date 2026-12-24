"""Exact checks for the page "Perpendiculars to the facets of a polytope". Standard Python only, fractions, no floats.
A solid in R^n is a list of rows (normal..., offset); row u says u.x + offset >= 0. Run: python3 check.py"""
import random
from fractions import Fraction as F
from itertools import combinations

def dot(a, b): return sum(x * y for x, y in zip(a, b))
def value(row, x): return dot(row, x) + row[-1]
def foot(row, x):
    k = F(value(row, x)) / dot(row[:-1], row[:-1])
    return [c - k * a for c, a in zip(x, row)]
def condition(U, i, j):
    """The row that says: the foot on plane i satisfies inequality j (times |u_i|^2)."""
    s, g = dot(U[i][:-1], U[i][:-1]), dot(U[i][:-1], U[j][:-1])
    return [s * p - g * q for p, q in zip(U[j], U[i])]
def rows(U, S): return [list(u) for u in U] + [condition(U, i, j) for i in S for j in range(len(U)) if j != i]

def best(R):
    """Exact linear programme: the largest t with row(x) >= t for all rows R. Returns t, x and weights y >= 0
    with sum 1 for which sum y_k row_k is the constant t. Simplex method on the dual problem, Bland's rule."""
    n, K = len(R[0]) - 1, len(R)
    m = n + 1
    A = [[F(R[k][r]) if r < n else F(1) for k in range(K)] for r in range(m)]
    T = [A[r] + [F(int(r == s)) for s in range(m)] + [F(int(r == n))] for r in range(m)]
    base = [K + r for r in range(m)]
    def run(cost, allowed):
        while True:
            # reduced costs
            enter = None
            for k in range(allowed):
                if k in base: continue
                if cost[k] - sum(cost[base[r]] * T[r][k] for r in range(m)) < 0: enter = k; break
            if enter is None: return
            q = [(T[r][-1] / T[r][enter], base[r], r) for r in range(m) if T[r][enter] > 0]
            r = min(q)[2]
            p = T[r][enter]; T[r] = [t / p for t in T[r]]
            for s in range(m):
                if s != r and T[s][enter]:
                    f = T[s][enter]; T[s] = [a - f * b for a, b in zip(T[s], T[r])]
            base[r] = enter
    run([0] * K + [1] * m, K + m)
    assert all(T[r][-1] == 0 for r in range(m) if base[r] >= K), "the solid is not bounded"
    cost = [F(R[k][-1]) for k in range(K)] + [F(0)] * m
    # artificial variables stay at zero: drive them out
    for r in range(m):
        if base[r] >= K:
            k = next(k for k in range(K) if T[r][k] != 0 and k not in base)
            p = T[r][k]; T[r] = [t / p for t in T[r]]
            for s in range(m):
                if s != r and T[s][k]:
                    f = T[s][k]; T[s] = [a - f * b for a, b in zip(T[s], T[r])]
            base[r] = k
    run(cost, K)
    y = [F(0)] * K
    for r in range(m): y[base[r]] = T[r][-1]
    pi = [sum(cost[base[r]] * T[r][K + s] for r in range(m)) for s in range(m)]
    x, t = [-v for v in pi[:n]], pi[n]
    assert t == sum(a * b for a, b in zip(y, cost)) and min(y) >= 0
    assert all(value(r, x) >= t for r in R)
    assert all(sum(y[k] * R[k][c] for k in range(K)) == 0 for c in range(n))
    return t, x, y


def common(U, S):
    """Largest t such that a point has all values >= t: values of the point itself and of its feet on the facets in S
    (the latter times |u_i|^2). t > 0: a point inside with all these feet inside their facets. t < 0: no point at all."""
    return best(rows(U, S))

def report(U):
    """(every n facets have a strictly good point, all facets together, bad sets of n + 1 facets)"""
    n, m = len(U[0]) - 1, len(U)
    small = all(common(U, S)[0] > 0 for S in combinations(range(m), n))
    bad = [tuple(i + 1 for i in S) for S in combinations(range(m), n + 1) if common(U, S)[0] < 0]
    return small, common(U, range(m))[0], bad

def show(v): return "(" + ", ".join(str(F(c)) for c in v) + ")"

SOLID = [(1, -1, 0, 97), (4, 1, 1, 0), (0, 3, -1, 0), (-4, 1, 1, 0), (-1, -1, 0, 39)]
SMALL = [(1, -1, 0, 50), (4, 1, 1, 0), (0, 3, -1, 0), (-4, 1, 1, 0), (-1, -1, 0, 20)]
POINTS = {1: (0, 20, 20), 2: (17, 21, 51), 3: (F(69, 4), F(43, 2), F(195, 4)), 4: (0, 38, 60)}
MULT = (152, 41, 30, 189)
CHAIN = [(5, 5, 2, -291), (-2, 13, -5, 0), (-10, 1, 3, 0), (-2, -7, -1, 234)]

def section1():
    print("1. the solid x - y >= -97, 4x + y + z >= 0, 3y >= z, 4x <= y + z, x + y <= 39")
    assert polytope(SOLID)
    for out, p in POINTS.items():
        assert all(value(u, p) > 0 for u in SOLID)
        print("   point", show(p), "inside; feet on the facets other than", out)
        for i in range(5):
            if i + 1 == out: continue
            f = foot(SOLID[i], p); v = [value(u, f) for u in SOLID]
            assert v[i] == 0 and all(v[j] > 0 for j in range(5) if j != i)
            print("      facet", i + 1, show(f), "the five values there:", show(v))
    for S in combinations(range(1, 6), 3):
        assert any(out not in S for out in POINTS)
    for k, row in enumerate(CHAIN):       # foot on facet k + 1 satisfies inequality k + 2
        c = condition(SOLID, k, k + 1); q = F(c[0], row[0])
        assert q > 0 and [q * t for t in row] == c
    s = [sum(m * r[c] for m, r in zip(MULT, CHAIN)) for c in range(4)]
    assert s == [0, 0, 0, -6]
    print("   every set of three facets avoids 1, 2, 3 or 4, so it has one of these points")
    print("   152, 41, 30, 189 times the four chain inequalities add up to", s[3], ">= 0: no point is good for 1, 2, 3, 4")
    print("   report (every 3 good, value for all 5, bad sets of 4):", report(SOLID)[0], report(SOLID)[1], report(SOLID)[2])

def section2():
    print("2. the version with 50 and 20 in place of 97 and 39: points that may lie on the surface")
    for out, p in {1: (0, 10, 10), 2: (10, 10, 30), 3: (9, 11, 25), 4: (0, 20, 30)}.items():
        assert all(value(u, p) >= 0 for u in SMALL)
        assert all(value(u, foot(SMALL[i], p)) >= 0 for i in range(5) if i + 1 != out for u in SMALL)
        print("   without facet", out, "point", show(p))
    t = common(SMALL, range(4))[0]
    print("   sets of three without a strictly good point:",
          [tuple(i + 1 for i in S) for S in combinations(range(5), 3) if common(SMALL, S)[0] == 0], "; for 1, 2, 3, 4 the value is", t)
    assert t < 0
    assert sum(152 * a for a in (-150,)) + 189 * 120 == -120

FOUR = [(1, -1, 0, 0, 97), (4, 1, 1, F(-3, 5), 0), (0, 3, -1, F(-1, 5), 0), (-4, 1, 1, 0, 0), (-1, -1, 0, F(1, 5), 39), (0, 0, 0, 1, 0)]
FIVE = [u[:-1] + (F(e, 10), u[-1]) for u, e in zip(FOUR, (0, 0, 0, -1, 0, 3))] + [(0, 0, 0, 0, 1, 0)]

def nowhere(U):
    """True if no point of the whole space, inside or outside, has all its feet inside the solid."""
    return best([condition(U, i, j) for i in range(len(U)) for j in range(len(U)) if j != i])[0] < 0

def section3():
    print("3. examples in dimensions 4 and 5")
    for U in (FOUR, FIVE):
        n = len(U[0]) - 1; r = report(U)
        assert polytope(U) and r[0] and r[1] < 0 and nowhere(U) and len(U) == n + 2
        print("   dimension", n, "with", n + 2, "facets: every", n, "good:", r[0], "; all together:", float(r[1]), "; bad sets of", n + 1, ":", r[2])
    for S in combinations(range(6), 4):
        t, x, y = common(FOUR, S)
        if S in ((0, 1, 2, 3), (2, 3, 4, 5)): print("      dimension 4, facets", [i + 1 for i in S], "point", show(x))

def tower(U, r, s, e, norm):
    """The step of Section 4 of PROOF.md; norm(u) is a rational number near |u|."""
    out = [tuple(u[:-1]) + (e * (r * norm(u) - u[-1] + dot(u[:-1], s)), u[-1]) for u in U]
    return out + [(0,) * (len(U[0]) - 1) + (e, 0)]

def section4():
    length = {2: F(141, 100), 18: F(424, 100), 10: F(316, 100)}
    U = tower(SOLID, 1, (-30, -30, -30), F(1, 1000), lambda u: length[dot(u[:-1], u[:-1])])
    r = report(U)
    assert polytope(U) and r[0] and r[1] < 0 and nowhere(U)
    print("4. the step from dimension 3 to 4 with r = 1, s = (-30, -30, -30), e = 1/1000: every 4 good:", r[0], "; all six:", float(r[1]))

def polytope(U):
    """Is the solid bounded, and does every row give a facet? (Solids with points inside, at most 10^6 from 0.)"""
    n, m = len(U[0]) - 1, len(U)
    box = [[k * int(c == j) for c in range(n)] + [1] for j in range(n) for k in (1, -1)]
    for j in range(n):              # bounded: no direction x with all normal.x >= 0 and largest coordinate +1 or -1
        for k in (1, -1):
            if best([list(u[:-1]) + [0] for u in U] + box + [[k * int(c == j) for c in range(n)] + [-1]])[0] >= 0: return False
    big = [r[:-1] + [10**6] for r in box]
    for i in range(m):              # facet i: without row i there would be points on the other side of plane i
        if best([list(U[j]) for j in range(m) if j != i] + [[-c for c in U[i]]] + big)[0] <= 0: return False
    return True

def section5():
    random.seed(5)
    for n, m, want, text in ((2, 3, 100, "triangles"), (2, 4, 100, "quadrilaterals"), (3, 4, 60, "tetrahedra")):
        seen = hyp = 0
        while seen < want:
            U = [tuple(random.randint(-9, 9) for _ in range(n)) + (random.randint(1, 30),) for _ in range(m)]
            if not all(any(u[:-1]) for u in U) or not polytope(U): continue
            seen += 1
            if all(common(U, S)[0] >= 0 for S in combinations(range(m), n)):
                hyp += 1
                assert common(U, range(m))[0] >= 0
        print("5.", want, "random", text + ":", hyp, "satisfy the assumption, and all of these have a point for all facets")

def section6():
    tilted = [u[:-1] + (F(e, 10), u[-1]) for u, e in zip(SMALL, (0, -3, 0, 0, 1))] + [(0, 0, 0, 1, 0)]
    changed = lambda b: [(1, -1, 0, b)] + SOLID[1:]
    s = [sum(m * r[c] for m, r in zip((152, 41, 30, 188), CHAIN)) for c in range(4)]
    f = foot(SOLID[2], POINTS[3])
    caught = [common(changed(96), range(5))[0] >= 0,              # 96 is too small: one point for all five facets
              not report(changed(98))[0],                         # 98 is too large: three facets have no point
              s[:3] != [0, 0, 0],                                 # a wrong multiplier
              min(value(u, f) for u in SOLID) < 0,                # the point without facet 3 has no foot there
              common(FOUR[:5] + [(0, 0, 0, 1, -30)], range(6))[0] > 0,   # base raised to height 30
              not polytope(tilted)]                               # not bounded, see the direction (1, 1, 3, 20)
    print("6.", sum(caught), "planted errors are caught")
    assert all(caught)

for part in (section1, section2, section3, section4, section5, section6): part()
print("ALL TESTS PASS")
