"""Tests for the paper. Standard library only, one process, well under a minute. Tests are not proofs.
Every planted error has to be noticed."""
import os
import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod

here = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(here, ".."), here, os.path.join(here, "table")]
from critgroups import (connected, det, interlace, inverse, jacobian, multigraphs, plus_one, quasi_trees,  # noqa: E402
                        reduced_laplacian, smith, two_connected)
import families  # noqa: E402
import verify  # noqa: E402

failed = []
rnd = random.Random(1)


def report(name, ok, extra=""):
    print(("ok    " if ok else "FAIL  ") + name + (f" [{extra}]" if extra else ""), flush=True)
    if not ok:
        failed.append(name)


def cycle(k):
    return [(i, i + 1) for i in range(k - 1)] + [(0, k - 1)]


def complete(k):
    return list(combinations(range(k), 2))


# ---------------------------------------------------------------- graphs
print("Section 6: 2-connected graphs of small exponent")


def potentials(v, edges, d):
    """phi_e for every edge e = ab: d units of current enter at a and leave at b, phi_e(b) = 0. Exact."""
    G = inverse(reduced_laplacian(v, edges))
    H = [[Fraction(0)] * v] + [[Fraction(0)] + r for r in G]
    return [[d * (H[x][a] - H[x][b] - H[b][a] + H[b][b]) for x in range(v)] for a, b in edges]


def level_lemma(v, edges, d):
    phi = potentials(v, edges, d)
    cur = [[p[a] - p[b] for a, b in edges] for p in phi]
    for i, (a, b) in enumerate(edges):
        p = phi[i]
        w = p[a]
        if any(x.denominator != 1 for x in p) or w < 1:
            return False
        if [x for x in range(v) if p[x] == max(p)] != [a] or [x for x in range(v) if p[x] == min(p)] != [b]:
            return False
        for j in range(1, int(w) + 1):
            high = {x for x in range(v) if p[x] >= j}
            if sum(abs(c) for (x, y), c in zip(edges, cur[i]) if (x in high) != (y in high)) != d:
                return False
    m = len(edges)
    if any(cur[i][j] != cur[j][i] for i in range(m) for j in range(i)):
        return False
    return sum(cur[i][i] for i in range(m)) == d * (v - 1)


RANGES = ((2, 6), (3, 6), (4, 6), (5, 6), (6, 5), (7, 3))
found, seen, tested, lemma, z3z2 = {}, 0, 0, True, Counter()
for v, top in RANGES:
    for E in multigraphs(v, top):
        if not two_connected(v, E):
            continue
        seen += 1
        J = jacobian(v, E)
        exponent = J[-1] if J else 1
        if exponent <= 6:
            found.setdefault(exponent, set()).add((v, len(E), J, tuple(sorted(Counter(E).values()))))
        if J and set(J[:-1]) <= {3} and J[-1] in (2, 6):
            z3z2[v, J] += 1
        if len(E) <= 6 or (exponent <= 6 and v <= 6):
            tested += 1
            lemma &= level_lemma(v, E, exponent)
EXPECTED = {
    1: {(2, 1, (), (1,))},
    2: {(2, 2, (2,), (2,))},
    3: {(2, 3, (3,), (3,)), (3, 3, (3,), (1,) * 3)},
    4: {(2, 4, (4,), (4,)), (4, 4, (4,), (1,) * 4), (4, 6, (4, 4), (1,) * 6)},
    5: {(2, 5, (5,), (5,)), (5, 5, (5,), (1,) * 5), (3, 4, (5,), (1, 1, 2)), (5, 10, (5, 5, 5), (1,) * 10)},
}
print(f"  {seen} labelled 2-connected multigraphs; (vertices, largest degree at most) = {RANGES}")
report("exponent 1 to 5: exactly the graphs of the list", all(found[k] == EXPECTED[k] for k in EXPECTED))
print("  exponent 6 (vertices, edges, group, multiplicities):", sorted(found[6]))
report("(Z/3)^r + Z/2: only r = 0 and r = 1", set(z3z2) == {(2, (2,)), (2, (6,)), (6, (6,))}, dict(z3z2))
report("levels, reciprocity, sum of the w_e", lemma, f"{tested} graphs")
report("planted: a path of two edges is not 2-connected, and the lemma on levels fails for it",
       not two_connected(3, [(0, 1), (1, 2)]) and not level_lemma(3, [(0, 1), (0, 1), (1, 2), (1, 2)], 2))
report("complete graphs K_4, K_5, K_6", [jacobian(k, complete(k)) for k in (4, 5, 6)] == [(4, 4), (5, 5, 5), (6,) * 4])

# ---------------------------------------------------------------- large last factor
print("Section 7: factors repeated without bound")


def doubled_path(n):
    """P_n[2K_1]: pairs x_i = 2i, y_i = 2i + 1, i = 0, ..., n - 1; both points of a pair are joined to both of the next."""
    return [(2 * i + p, 2 * i + 2 + q) for i in range(n - 1) for p in (0, 1) for q in (0, 1)]


# Both families are due to A. Nifa, doi:10.5281/zenodo.22859833.
report("Nifa: P_n[2K_1] is 2-connected with exponent 8", all(
    two_connected(2 * n, doubled_path(n)) and jacobian(2 * n, doubled_path(n))[-1] == 8 for n in range(3, 8)), "n = 3 to 7")
report("Nifa: with one more edge in the first pair, 2r + 2 vertices, 4r + 1 edges, the group is (Z/8)^r", all(
    len(doubled_path(r + 1)) == 4 * r and two_connected(2 * r + 2, doubled_path(r + 1) + [(0, 1)])
    and jacobian(2 * r + 2, doubled_path(r + 1) + [(0, 1)]) == (8,) * r for r in range(1, 7)), "r = 1 to 6")
report("planted: two more edges in the first pair change the group", jacobian(6, doubled_path(3) + [(0, 1)] * 2) != (8, 8))

print("Section 7: large last factor")


def network(q, p, a, b, fresh):
    """Edges of N(q/p) between a and b. fresh: list with the next unused vertex."""
    if q == p == 1:
        return [(a, b)]
    if q > p:
        c = fresh[0]
        fresh[0] += 1
        return [(a, c)] + network(q - p, p, c, b, fresh)
    return [(a, b)] + network(q, p - q, a, b, fresh)


def graph(n0, qp):
    fresh = [2]
    E = [(0, 1)] * n0
    for q, p in qp:
        E += network(q, p, 0, 1, fresh)
    return fresh[0], E


def choice(ds, t):
    """The choice of a, b, p_r, p_{r+1}, n0 in the proof for d_r = t d_{r-1}, or None."""
    c = ds[-1]
    a, b = (1, 1) if c % 2 else (1, 2) if t % 2 else (2, 2) if t % 4 == 0 else (2, 4)
    fixed = a * b * sum(c // d for d in ds)
    for p in range(1, c * a + 1):
        if gcd(p, c * a) > 1:
            continue
        for q in range(1, c * b + 1):
            rest = t - fixed - b * p - a * q
            if gcd(q, c * b) == 1 and rest > 0 and rest % (c * a * b) == 0:
                return rest // (c * a * b), [(d, 1) for d in ds] + [(c * a, p), (c * b, q)]
    return None


ok, smiths, choices = True, 0, 0
for ds in ((1,), (2,), (3,), (4,), (5,), (6,), (7,), (12,), (30,), (3, 3), (5, 5), (2, 6), (3, 3, 3), (5, 5, 5), (2, 2, 4)):
    c, r = ds[-1], len(ds) + 1
    low = (r + 2) * c if c % 2 else 8 * (r + 2) * c
    for t in range(low, low + 8 * c):
        got = choice(ds, t)
        choices += 1
        ok &= got is not None
        if got and t < low + 4 and c < 12:
            v, E = graph(*got)
            ok &= jacobian(v, E) == tuple(d for d in ds + (c * t,) if d > 1) and (v > 40 or two_connected(v, E))
            smiths += 1
report("the choice exists for all residues from the bound on, and the graph has the group", ok, f"{choices} choices, {smiths} graphs")
v, E = graph(*choice((5, 5), 23))
report("planted: one more edge between the two poles changes the group", jacobian(v, E) == (5, 5, 115) != jacobian(v, E + [(0, 1)]))
report("control: below the bound the choice can fail", choice((30,), 282) is None and choice((30,), 283) is not None)

# ---------------------------------------------------------------- pairs excluded by Lemma 3
print("Section 3: pairs of entries")


def allowed(d, w, x, u, y):
    """Lemma 3 for w_e = w, w_f = x and entries u, y; all four bounds."""
    p = u * y
    return (d * abs(u - y) <= 2 * min(w * x - p, (d - w) * (d - x) - p)
            and d * abs(u + y) <= 2 * min(w * (d - x) + p, (d - w) * x + p))


def pairs(d, w, x, test):
    top = min(w, x)
    return {(u, y) for u in range(-top, top + 1) for y in range(-top, top + 1) if test(u, y) and allowed(d, w, x, u, y)}


def odd(u, y):
    return u % 2 == 1 and y % 2 == 1


def even(u, y):
    return u % 2 == 0 and y % 2 == 0


ok = all(pairs(d, 1, x, lambda u, y: (u - y) % 2 == 0) - {(0, 0)} == ({(1, 1), (-1, -1)} if x == 1 else set())
         for d in range(3, 16, 2) for x in range(1, (d + 1) // 2))
ok &= all(abs(u) != 2 and abs(y) != 2 or u == y for u, y in pairs(5, 2, 2, lambda u, y: (u - y) % 2 == 0))
ok &= not pairs(6, 1, 3, odd)
ok &= all(u == y for u, y in pairs(6, 2, 2, even))
ok &= all(u == 0 or y == 0 for u, y in pairs(6, 2, 3, even))
ok &= not allowed(10, 3, 4, 2, -2) and not allowed(10, 3, 4, -2, 2)
ok &= {(u, y) for u in (-3, -1, 1, 3) for y in (-3, -1, 1, 3) if allowed(10, 3, 5, u, y)} == set(product((-1, 1), repeat=2))
report("table of excluded pairs", ok)

# ---------------------------------------------------------------- chord diagrams
print("Sections 2 to 5: chord diagrams")


def matchings(points):
    if not points:
        yield []
        return
    a = points[0]
    for i in range(1, len(points)):
        for rest in matchings(points[1:i] + points[i + 1:]):
            yield [(a, points[i])] + rest


def words(m):
    for M in matchings(list(range(2 * m))):
        w = [0] * (2 * m)
        for i, (a, b) in enumerate(M):
            w[a] = w[b] = i
        yield w


def forbidden(g):
    return len(g) >= 2 and (set(g) in ({3}, {5}) or (len(g) >= 3 and set(g[:-1]) == {3} and g[-1] == 6))


count, bad, control, trees, small = 0, 0, 0, True, set()
for m in range(1, 7):
    for w in words(m):
        A = interlace(w)
        g, con = smith(plus_one(A)), connected(A)
        count += con
        bad += con and forbidden(g)
        control += (not con) and forbidden(g)
        if con and prod(g) <= 12:
            small.add(g)
        if m <= 5:
            Q = quasi_trees(w)
            trees &= len(Q) == prod(g) and all((det([[A[i][j] for j in T] for i in T]) == 1) == (frozenset(T) in set(Q))
                                               for n in range(1, m + 1) for T in combinations(range(m), n))
for w in words(7):
    A = interlace(w)
    n = det(plus_one(A))
    if n in (9, 25, 27, 54, 81) and connected(A):
        count += 1
        bad += forbidden(smith(plus_one(A)))
report("quasi-trees from the definition = principal minors 1, for all diagrams with up to 5 chords", trees)
report("no excluded group for a connected diagram with up to 7 chords", bad == 0, f"{count} connected diagrams looked at")
report("control: excluded groups are found when the interlace graph is not connected", control > 0, f"{control} diagrams")

ok1 = okT = okS = True
tight = broken = 0
for trial in range(250):
    m = rnd.randint(3, 8)
    w = [i for i in range(m)] * 2
    rnd.shuffle(w)
    A = interlace(w)
    Q = quasi_trees(w)
    n = len(Q)
    z = frozenset(i for i in range(m) if rnd.random() < 0.5)
    X = [[(i == j) - x if i in z else x for j, x in enumerate(r)] for i, r in enumerate(inverse(plus_one(A)))]
    T = [q ^ z for q in Q]
    okS &= all(2 * sum(X[i][k] * X[j][k] for k in range(m)) == X[i][j] + X[j][i] for i in range(m) for j in range(m))
    S = [i for i in range(m) if rnd.random() < 0.5]
    minor = det([[int(n * X[i][j]) for j in S] for i in S])
    okT &= minor == n ** (len(S) - 1) * sum(not (t & set(S)) for t in T) if S else True
    for e, f in combinations(range(m), 2):
        st = Counter((e in t, f in t) for t in T)
        a, b = n * abs(X[e][f] - X[f][e]) / 2, n * abs(X[e][f] + X[f][e]) / 2
        ok1 &= a <= min(st[False, False], st[True, True]) and b <= min(st[False, True], st[True, False])
        tight += a > 0 and a == min(st[False, False], st[True, True])
        broken += b > min(st[False, False], st[True, True])
report("Lemma 2(a) and (b), random diagrams and twists", okT and okS)
report("Lemma 3, random diagrams and twists", ok1, f"equality for a in {tight} pairs")
report("planted: Lemma 3 with the two bounds exchanged fails", broken > 0, f"{broken} pairs")

# ---------------------------------------------------------------- K_5 and R_10
print("Section 7: K_5 and R_10")


def from_block(N):
    r, c = len(N), len(N[0])
    A = [[0] * (r + c) for _ in range(r + c)]
    for i in range(r):
        for j in range(c):
            A[i][r + j], A[r + j][i] = N[i][j], -N[i][j]
    return A


def unimodular(A):
    m = len(A)
    return all(det([[A[i][j] for j in S] for i in S]) in (0, 1) for n in range(1, m + 1) for S in combinations(range(m), n))


# K_5 with the star at vertex 0 as spanning tree; the edge ij, i < j, is (0j) - (0i)
pairs5 = list(combinations(range(1, 5), 2))
K5 = from_block([[(-1 if i == t else 1 if j == t else 0) for i, j in pairs5] for t in range(1, 5)])
circ = [-1, 1, 0, 0, 1]
R10 = from_block([[circ[(j - i) % 5] for j in range(5)] for i in range(5)])
report("both matrices are principally unimodular and connected", all(unimodular(A) and connected(A) for A in (K5, R10)))
report("their groups are (5,5,5) and (3,3,3,6)", smith(plus_one(K5)) == (5, 5, 5) and smith(plus_one(R10)) == (3, 3, 3, 6))


def normal_form(A, d):
    X = inverse(plus_one(A))
    return [[int(d * ((i == j) - x if r[i] * 2 > 1 else x)) for j, x in enumerate(r)] for i, r in enumerate(X)]


W = normal_form(K5, 5)
report("K_5: w = 2, symmetric, six entries +-1 in each row",
       all(sorted(map(abs, r)) == [0] * 3 + [1] * 6 + [2] for r in W) and W == [list(r) for r in zip(*W)])
H = normal_form(R10, 6)
report("R_10: w = 3, all other entries +-1", all(sorted(map(abs, r)) == [1] * 9 + [3] for r in H))
C4 = [[0, 1, 0, 1], [-1, 0, 1, 0], [0, -1, 0, 1], [-1, 0, -1, 0]]
report("planted: a signed 4-cycle with group (3,3) is not principally unimodular", smith(plus_one(C4)) == (3, 3) and not unimodular(C4))

# ---------------------------------------------------------------- groups that occur
print("Section 7: groups that occur")
report("Theorem 2, Z/d + Z/d", families.run())
NEAR = {"abcabc": (2, 2), "cedfbcaeadbf": (3, 6), "chfdajhdfebceibiagjg": (3, 3, 15), "cfekcafbdihlgegkhiljbjda": (3, 3, 3, 12),
        "ehafhfbdgcdeabcg": (5, 10), "bhgdahjibdcfgejfaice": (5, 5, 10), "alhbhedcikjkfjablifecgdg": (5, 5, 15),
        "fhlbeajmichkndbkoladojnefmgcig": (5, 5, 5, 30), "aghbgfceaedcfbidih": (7, 7), "mlcenbkgjkcfineifbaldahjhdmg": (7, 7, 14)}
report("groups close to the excluded ones", all(connected(interlace(w)) and smith(plus_one(interlace(w))) == g for w, g in NEAR.items()),
       f"{len(NEAR)} diagrams")
report("Theorem 4, table up to order 180", verify.run())

print("ALL TESTS PASS" if not failed else f"FAILED: {failed}")
sys.exit(bool(failed))
