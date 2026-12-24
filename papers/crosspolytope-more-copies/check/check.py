"""Checks for the paper. Whole numbers and exact fractions only, standard library only. No SAT solver.
The three formulas come from formulas.py; here they are tested with separate code, and lrat.py verifies the certificates.
Every test runs a second time with a planted error (e = 1) and must then fail."""
import os
import random
from fractions import Fraction
from itertools import combinations, permutations, product

import formulas
import lrat

here = os.path.dirname(os.path.abspath(__file__))
sign = lambda t: 1 if t >= 0 else -1


def need(ok, what):
    if not ok:
        raise AssertionError(what)


def taxi(x, y):
    return sum(abs(a - b) for a, b in zip(x, y))


def signs(d):
    return list(product((1, -1), repeat=d))


# ---------------------------------------------------------------- Section 4: the graph H_d
def point(p, l):
    """the point of the vertex (p, l), times 2d - 1; labels are counted from 0"""
    return tuple((1 if i == l else 2) * s for i, s in enumerate(p))


def adjacent(v, w):
    same = {i for i, (a, b) in enumerate(zip(v[0], w[0])) if a == b}
    return len(same) <= 1 or len(same) == 2 and same == {v[1], w[1]}


def graph(d):
    return [(p, l) for p in signs(d) for l in range(d)]


def distances(e=0):
    for d in range(3, 7):
        V, far = graph(d), 2 * (2 * d - 3)                      # twice the ratio (2d-3)/(2d-1), times 2d - 1
        X = {v: point(*v) for v in V}
        corner = [tuple(s * (2 * d - 1) if i == j else 0 for i in range(d)) for j in range(d) for s in (1, -1)]
        need(all(taxi(c, x) >= far + e for c in corner for x in X.values()), "vertex and point")
        need(all((taxi(X[v], X[w]) >= far) == adjacent(v, w) for v, w in combinations(V, 2)), "graph")
    return "Lemma 8: distances and the graph H_d, d = 3,...,6"


SIX = "555 111 354 333 000 021 444 222".split()                 # labels 1, 2, 3; the corner p has the number b1 + 2 b2 + 4 b3, b = 1 for the sign -


def six_colours(e=0):
    for d in (3, 4, 5):
        down = lambda v: (v[0][:-1], v[1] % d if e == 0 else min(v[1], d - 1))
        if e == 0 or d == 3:
            need(all(adjacent(down(v), down(w)) for v, w in combinations(graph(d + 1), 2) if adjacent(v, w)), "homomorphism")
    c = lambda v: SIX[sum(2 ** i for i, s in enumerate(v[0]) if s < 0)][(v[1] + e) % 3]
    need(all(c(v) != c(w) for v, w in combinations(graph(3), 2) if adjacent(v, w)), "six colours")
    clique = [((1, 1, 1), 0), ((1, 1, -1), 1), ((1, -1, 1), 2), ((-1, 1, -1), 2), ((-1, -1, 1), 1), ((-1, -1, -1), 0)]
    need(all(adjacent(v, w) for v, w in combinations(clique, 2)), "clique")
    return "Lemma 10: H_3 has a colouring with 6 colours and 6 pairwise adjacent vertices; H_{d+1} -> H_d for d = 3, 4, 5"


# ---------------------------------------------------------------- Section 4: faces
def near(p, l, q, m):
    """a plus vertex at the corner p and a minus vertex at the corner q of a face, from the distances in the cube with two more places"""
    n = len(p)
    v, w = [2 * x - 1 for x in p] + [1, 1], [1 - 2 * x for x in q] + [-1, -1]
    return taxi(point(v, l), point(w, m)) >= 2 * (2 * (n + 2) - 3)


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            h = v.bit_length()
            if h not in pivots:
                pivots[h] = v
                break
            v ^= pivots[h]
    return len(pivots)


def local_faces(e=0):
    for n in (1, 2, 3):
        C, free, other = list(product((0, 1), repeat=n)), range(n), n
        see = {(p, l): {(q, m) for q in C for m in range(n + 1) if near(p, l, q, m)} for p in C for l in range(n + 1)}
        need(all(see[p, other] <= see[p, l] for p in C for l in free), "a label that is not free")
        V = [(p, l) for p in C for l in free]
        N = {v: {w for w in see[v] if w[1] in free} for v in V}
        if n == 1:
            need(all(N[v] == set(V) for v in V), "edge")
        if n == 2:
            need(all(len(N[v]) == 7 for v in V) and len({frozenset(set(V) - N[v]) for v in V}) == 8, "square")
        if n == 3:
            index = {v: i for i, v in enumerate(V)}
            facets = [sorted(index[v] for v in V if w in N[v]) for w in V]
            S = [sorted({s for f in facets for s in combinations(f, r + 1)}) for r in range(4)]
            need([len(s) for s in S] == [24, 276, 2024, 9168], "number of simplices")
            ranks = [1]
            for r in range(1, 4):
                at = {s: i for i, s in enumerate(S[r - 1])}
                ranks.append(rank(sum(1 << at[s[:i] + s[i + 1:]] for i in range(r + 1)) for s in S[r]))
            need([len(S[r]) - ranks[r] - ranks[r + 1] for r in range(3)] == [0, 0, e], "homology")
    return "Lemma 11: squares, and faces of dimension 3 with 24, 276, 2024, 9168 simplices and reduced Betti numbers 0, 0, 0"


def corners_of(F):
    return [p for p in product((0, 1), repeat=4) if all(x == "*" or x == y for x, y in zip(F, p))]


def Psi(F, e=0):
    """the chain of the face F, written with 0, 1 and * for a free place; simplices are sets of (corner, label)"""
    free, low, chain = [i for i in range(4) if F[i] == "*"], corners_of(F)[0], set()
    for order in permutations(free):
        P = [tuple(1 if i in order[:r] else x for i, x in enumerate(low)) for r in range(len(free) + 1)]
        one, two = [(p, 0) for p in P], [(p, 1) for p in P]
        if len(free) < 3 or 0 in free or e:
            parts = [one]
        else:
            parts = [[two[0], one[0], one[1], one[2]], [two[0], one[1], one[2], two[3]], [one[1], one[2], two[3], one[3]]]
        for s in parts:
            chain ^= {frozenset(s)}
    return chain


def boundary(chain):
    total = set()
    for s in chain:
        for v in s:
            total ^= {s - {v}}
    return total


def faces_of(F):
    return [F[:i] + (x,) + F[i + 1:] for i in range(4) if F[i] == "*" for x in (0, 1)]


def total(F, e=0):
    chain = set()
    for E in faces_of(F):
        chain ^= Psi(E, e)
    return chain


def chain_map(e=0):
    n = 0
    for F in product((0, 1, "*"), repeat=4):
        if F.count("*") <= 3:
            n += 1
            need(all(any(all(near(p, l, q, m) for p, l in s) for q in corners_of(F) for m in range(4)) for s in Psi(F, e)), "a common near vertex")
            need(all(p in corners_of(F) for s in Psi(F, e) for p, l in s), "corners")
            if "*" in F:
                need(boundary(Psi(F, e)) == total(F, e), "chain map")
    z = total(("*",) * 4, e)
    need(len(z) == 72 and not boundary(z), "z_0")
    return f"Lemma 12: Psi on {n} faces; z_0 has 72 simplices"


# ---------------------------------------------------------------- Section 4: the formulas and the certificates
class Expected:
    """the clauses that must be there, for values number 0, 1, ... with the colours 1..5"""
    def __init__(self, values):
        x = lambda i: range(5 * i + 1, 5 * i + 6)
        self.x = x
        self.clauses = {frozenset(x(i)) for i in range(values)} | {frozenset((-a, -b)) for i in range(values) for a, b in combinations(x(i), 2)}

    def different(self, i, j):
        self.clauses |= {frozenset((-a, -b)) for a, b in zip(self.x(i), self.x(j))}


def split(F, expected, base):
    """compares with the expected clauses; gives back the other clauses in the variables up to base, and those with later variables"""
    C = {frozenset(c) for c in F.clauses}
    need(expected <= C, "a clause is missing")
    need(max(abs(x) for c in C for x in c) == F.n, "number of variables")
    rest = C - expected
    return [c for c in rest if all(abs(x) <= base for x in c)], [c for c in rest if any(abs(x) > base for x in c)]


def renaming_is_harmless(clauses):
    """for all colours of the values in these clauses the colours can be renamed so that the clauses are true: we try the order of first use"""
    first = {next((-x - 1) // 5 for x in c if x < 0): sum(x > 0 for x in c) for c in clauses}
    order = sorted({(abs(x) - 1) // 5 for c in clauses for x in c}, key=lambda i: first.get(i, 0))
    checks = {i: [] for i in order}
    for c in clauses:
        checks[max(((abs(x) - 1) // 5 for x in c), key=order.index)].append([((abs(x) - 1) // 5, (abs(x) - 1) % 5 + 1, x > 0) for x in c])
    count = 0

    def go(k, colour, used):
        nonlocal count
        if k == len(order):
            count += 1
            return
        for b in range(1, min(used + 1, 5) + 1):
            colour[order[k]] = b
            need(all(any((colour[i] == a) == s for i, a, s in c) for c in checks[order[k]]), "renaming")
            go(k + 1, colour, max(used, b))
    go(0, {}, 0)
    return len(order), count


def two_sides(n, e):
    V = [(p, l) for p in product((0, 1), repeat=n) for l in range(n)]
    E = Expected(2 * len(V))
    for i, v in enumerate(V):
        for j, w in enumerate(V):
            if near(*v, *w) or e and v[0] == tuple(1 - x for x in w[0]):
                E.different(i, len(V) + j)
    return V, E


def formula_face3(e=0):
    V, E = two_sides(3, e)
    rest, later = split(formulas.face3(), E.clauses, 240)
    occurs = {frozenset(5 * (i + 24 * side) + b for i in range(24)) for side in (0, 1) for b in range(1, 6)}
    need(occurs <= set(rest) and not later, "all colours occur")
    k, n = renaming_is_harmless([c for c in rest if c not in occurs])
    return f"formula face3: {len(formulas.face3().clauses)} clauses; renaming tested for {n} colourings of {k} values"


def formula_face4(e=0):
    """each auxiliary variable is recognised by its truth table; so the meaning of the last five clauses is known"""
    V, E = two_sides(4, e)
    rest, later = split(formulas.face4(), E.clauses, 640)
    k, n = renaming_is_harmless(rest)
    ends = {next(iter(c)) for c in later if len(c) == 1}
    gates = {}
    for c in later:
        if len(c) > 1:
            gates.setdefault(max(map(abs, c)), []).append(c)
    need(sorted(gates) == list(range(641, formulas.face4().n + 1)), "each auxiliary variable is defined by earlier ones")
    means = {}
    for v, clauses in sorted(gates.items()):
        inputs = sorted({abs(x) for c in clauses for x in c} - {v})
        table = []
        for bits in product((False, True), repeat=len(inputs)):
            value = dict(zip(inputs, bits))
            good = [t for t in (False, True) if all(any((value | {v: t})[abs(x)] == (x > 0) for x in c) for c in clauses)]
            need(len(good) == 1, "not a definition")
            table.append(good[0])
        rows = list(product((False, True), repeat=len(inputs)))
        if table == [any(r) for r in rows] and all(i <= 320 for i in inputs):
            need(len({(i - 1) % 5 for i in inputs}) == 1, "one colour")
            means[v] = ("occurs", frozenset(V[(i - 1) // 5] for i in inputs), (inputs[0] - 1) % 5)
        elif table == [all(r) for r in rows]:
            kinds, simplices, colours = zip(*(means[i] for i in inputs))
            need(set(kinds) == {"occurs"} and len(set(simplices)) == 1 and len(set(colours)) == len(colours) == 4, "four colours of one simplex")
            means[v] = ("sum", {simplices[0]}, 10 - sum(colours))
        else:
            need(table == [sum(r) % 2 == 1 for r in rows] and len(inputs) == 2, "gate")
            (a, A, b), (a2, A2, b2) = (means[i] for i in inputs)
            need(a == a2 == "sum" and b == b2 and not A & A2, "sum")
            means[v] = ("sum", A | A2, b)
    need(sorted(means[v][2] for v in ends) == [0, 1, 2, 3, 4] and all(means[v][0] == "sum" and means[v][1] == total(("*",) * 4) for v in ends), "z_0")
    return f"formula face4: {len(formulas.face4().clauses)} clauses, {len(gates)} definitions; renaming tested for {n} colourings of {k} values"


def formula_h4(e=0):
    V = [(tuple(1 - 2 * x for x in p), l) for p in product((0, 1), repeat=4) for l in range(4)]
    E = Expected(64)
    for i, j in combinations(range(64), 2):
        if taxi(point(*V[i]), point(*V[j])) >= 10 - 2 * e:
            E.different(i, j)
    rest, later = split(formulas.h4(), E.clauses, 320)
    need(not later and all(len(c) == 1 for c in rest), "fixed colours")
    fixed = [divmod(next(iter(c)) - 1, 5) for c in rest]
    need(len({c for i, c in fixed}) == len(fixed) and all(adjacent(V[i], V[j]) for (i, a), (j, b) in combinations(fixed, 2)), "clique")
    return f"formula h4: {len(formulas.h4().clauses)} clauses"


def certificates(e=0):
    """the planted error turns the sign of the last clause of the formula; it has to be noticed for each formula"""
    out, noticed = [], 0
    for name in ("h4", "face3", "face4"):
        n, clauses = lrat.parse(formulas.FORMULAS[name]().text())
        if e:
            clauses[-1] = tuple(-x for x in clauses[-1])
        try:
            steps = lrat.verify(clauses, lrat.read(os.path.join(here, "cert", name + ".lrat.xz")))
            out.append(f"{name} {steps} steps")
        except lrat.Wrong as error:
            need(e, (name, error))
            noticed += 1
    need(noticed < 3, "changed formulas")
    for formula in ([(1, 2), (-1,)], [(1, 2), (-2,)]):          # can be satisfied; (1, 2) is not a unit clause, so the step must be refused
        try:
            lrat.verify(formula, ["3 0 1 2 0"])
        except lrat.Wrong:
            continue
        need(False, "the checker accepts a wrong step")
    return "certificates verified: " + ", ".join(out)


CONTROL = ("1111 3333 4444 4444 1111 1111 1111 5544 3333 4333 2222 5333 1111 5333 2222 3333",
           "2222 2222 5333 1111 4222 2222 3333 2222 5555 2111 1111 1111 4444 2222 5444 1111")


def control(e=0):
    """without the rule for labels an odd number is possible, so Lemma 13 (b) is not empty"""
    C = list(product((0, 1), repeat=4))
    f, g = ({(p, l): int(word[l]) for p, word in zip(C, side.split()) for l in range(4)} for side in CONTROL)
    need(all(f[v] != g[w] for v in f for w in g if sum(a != b for a, b in zip(v[0], w[0])) <= 1), "neighbours")
    odd = [sum({f[v] for v in s} == set(range(1, 6)) - {b} for s in total(("*",) * 4)) % 2 for b in range(1, 6)]
    need(odd == [1 - e] * 5, odd)
    need(any(f[v] == g[w] for v in f for w in g if near(*v, *w)), "the label rule is broken")
    return "control: odd numbers occur when the rule for labels is left out"


# ---------------------------------------------------------------- Sections 2 and 3: covers, exactly
def inverse_denominators(d, D):
    """D times the inverse of every regular matrix whose rows are unit vectors or vectors of signs is a matrix of whole numbers"""
    rows = [tuple(int(i == j) for i in range(d)) for j in range(d)] + [(1,) + s for s in signs(d - 1)]
    for M in combinations(rows, d):
        A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(d)] for i, r in enumerate(M)]
        for c in range(d):
            k = next((r for r in range(c, d) if A[r][c]), None)
            if k is None:
                break
            A[c], A[k] = A[k], A[c]
            A[c] = [x / A[c][c] for x in A[c]]
            for r in range(d):
                if r != c and A[r][c]:
                    A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
        else:
            need(all((D * x).denominator == 1 for r in A for x in r[d:]), "denominator")


def cells(d):
    """One inner point, times D(d+1), for each cell into which the planes with x_i or +-x_1+-...+-x_d a whole number cut the unit cube.
    The corners of the cells lie in (1/D)Z^d. The mean of d+1 corners in general position is an inner point with coordinates in 1/(D(d+1))Z."""
    D = {3: 2, 4: 4}[d]
    inverse_denominators(d, D)
    q, forms, found = D * (d + 1), [(1,) + s for s in signs(d - 1)], {}
    for x in product(range(1, q), repeat=d):
        values = [sum(a * b for a, b in zip(s, x)) for s in forms]
        if all(v % q for v in values):
            found.setdefault(tuple(v // q for v in values), x)
    return q, list(found.values())


CELLS = {}


def exact(centres, R, r, free=()):
    """Is the ball of radius R covered by balls of radius r with these whole centres? On a cell every distance is linear, and it is a whole number
    on planes of the arrangement only; so it is enough to test one inner point of each cell. free: places where the cover is symmetric."""
    d = len(centres[0])
    for i in free:
        need({c[:i] + (-c[i],) + c[i + 1:] for c in centres} == set(centres), "symmetry")
    q, inner = CELLS.get(d) or CELLS.setdefault(d, cells(d))
    count, scaled = 0, [tuple(q * x for x in c) for c in centres]
    for cube in product(*(range(0 if i in free else -R, R) for i in range(d))):
        for y in inner:
            x = [q * a + b for a, b in zip(cube, y)]
            if sum(map(abs, x)) < q * R:
                count += 1
                if not any(taxi(x, c) < q * r for c in scaled):
                    return False, count
    return True, count


def units(d, s):
    return [tuple(t if i == j else 0 for i in range(d)) for j in range(d) for t in (s, -s)]


def both(*points):
    return [tuple(s * x for x in p) for p in points for s in (1, -1)]


TWELVE = both((1, 2, 2), (1, 2, -2), (2, -1, 0))
FOUR = [(a, b) for a in (3, -3) for b in (3, -3)]               # times 1/4
SIXER = [(2, 2, 0, 0), (2, -2, 0, 0)] + [(-2, 0, a, b) for a in (3, -3) for b in (3, -3)]      # times 1/4


def covers(e=0):
    """the planted error takes away the last copy; it has to be noticed for each cover"""
    out, noticed = [], 0
    for name, C, R, r, free, m in (("10 copies, 3/5", units(3, 4) + [c + (0,) for c in FOUR], 10, 6, (0, 1, 2), 10),
                                   ("12 copies, 4/7", units(3, 3) + TWELVE, 7, 4, (), 12),
                                   ("14 copies, 7/13", units(3, 6) + both((2, 2, -2), (5, 5, 4), (-4, 5, -5), (5, -4, -5)), 13, 7, (), 14),
                                   ("14 copies in dimension 4, 9/13", units(4, 4) + SIXER, 13, 9, (1, 2, 3), 14)):
        need(len(set(C)) == m, "number of copies")
        ok, n = exact(C[:-1] if e else C, R, r, () if e else free)
        need(ok or e, name)
        noticed += not ok
        out.append(f"{name} ({n} cells)")
    need(noticed < 4, "a copy less")
    return "exact covers: " + "; ".join(out)


def twelve_by_hand(e=0):
    """the corners in the proof of Theorem 3 (a)"""
    piece = [(1, 1, 1), (3, 3, 1), (3, 1, 3), (1, 3, 3)]
    need([taxi(t, (1, 2, 2)) for t in piece] == [2, 4, 4, 2 + e], "first piece")
    flip = lambda t: (t[0], -t[1], t[2])
    cut = [(2, 2, 1), (2, 1, 2), (2, 3, 2), (2, 2, 3)]
    need(sorted(cut) == sorted(tuple((a + b) // 2 for a, b in zip(s, t)) for s in piece if s[0] == 1 for t in piece if t[0] == 3), "cut")
    need(all(taxi(flip(t), (2, -1, 0)) <= 4 for t in piece[1:3] + cut), "second piece")
    need(all(taxi(flip(t), (-1, -2, 2)) == 4 for t in (piece[0], piece[3], *cut)), "third piece")
    C = units(3, 3) + TWELVE
    need(sum(taxi(x, c) <= 4 for x in [(2, 2, 2)] for c in C) == 1 and max(min(taxi(x, c) for c in C) for x in piece + list(map(flip, piece))) == 4, "examples")
    return "Theorem 3 (a): the corners of the pieces"


# ---------------------------------------------------------------- Section 3: dimension 3
FORMS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))      # the coordinates u_1,...,u_4; their sum is 0 and the norm of x is max |u_j|


def u(x):
    return tuple(sum(a * b for a, b in zip(s, x)) for s in FORMS)


def u_cells(points, r, lo, hi):
    """The planes with u_j a whole number cut the space into open cells. A cell is given by the whole parts of u_1,...,u_4; as sum u_j = 0,
    these add up to -1, -2 or -3. For each cell with whole parts from lo to hi - 1: the set of the points (with whole u) that have
    distance less than r from the points of the cell, as the bits of a number. (On a cell all these distances are less or all are more than r.)"""
    near = [{a: sum(1 << i for i, x in enumerate(points) if x[j] - r <= a and a + 1 <= x[j] + r) for a in range(lo, hi)} for j in range(4)]
    for a, b in product(range(lo, hi), repeat=2):
        first = near[0][a] & near[1][b]
        for c in range(lo, hi):
            three = first & near[2][c]
            for t in (1, 2, 3):
                if lo <= -t - a - b - c < hi:
                    yield three & near[3][-t - a - b - c]


def orbit(t):
    """all points that come from t by a permutation and changes of signs"""
    return {tuple(s * x for s, x in zip(e, p)) for p in permutations(t) for e in signs(3)}


WEIGHTS = {12: (7, 4, {(1, 3, 3): 3, (2, 2, 3): 2}, 48, 120, 18),
           13: (9, 5, {(1, 4, 4): 2, (2, 3, 4): 1, (1, 1, 1): 1}, 80, 104, 14),
           14: (13, 7, {(1, 6, 6): 43, (2, 5, 6): 19, (3, 4, 6): 15, (1, 3, 3): 8, (1, 2, 2): 5, (1, 1, 1): 8}, 176, 3040, 376)}


def weights(e=0):
    """The largest weight in an open copy, for all real centres. It is enough to take one centre in each open cell: a centre on a plane has
    no more points than the cells beside it, because the copies are open. The planted error makes the copies larger by 1/R; it has to be noticed for each m."""
    out, noticed = [], 0
    for m, (R, r, table, number, everything, most) in WEIGHTS.items():
        W = {x: w for t, w in table.items() for x in orbit(t)}
        need(all(taxi(x, (0, 0, 0)) <= R and all(taxi(x, c) >= 2 * r for c in units(3, R)) for x in W), "far from the corners")
        need(len(W) == number and sum(W.values()) == everything and (m - 6) * most < everything, "total weight")
        X = [u(x) for x in W]
        reach = max(map(max, X)) + r + 1
        sets = {}
        for s in u_cells(X, r + e, -reach, reach):
            sets[s] = sets.get(s, 0) + 1
        classes = [(w, sum(1 << i for i, x in enumerate(W) if W[x] == w)) for w in set(W.values())]
        best = max(sum(w * bin(s & c).count("1") for w, c in classes) for s in sets)
        need(best == most or e, (m, best))
        noticed += (m - 6) * best >= everything
        out.append(f"{m} copies, {r}/{R}: {m - 6} x {best} = {(m - 6) * best} < {everything} ({sum(sets.values())} cells of centres)")
    need(noticed < 3, "larger copies")
    return "weights: " + "; ".join(out)


THIRTEEN = [(2, 2, 0), (-2, -2, 2), (-2, -2, -2), (-2, 3, 3), (-2, 3, -3), (3, -2, 3), (3, -2, -3)]     # times 1/9
FREE = {12: (7, 4, TWELVE), 13: (9, 5, THIRTEEN), 14: (13, 7, both((2, 2, -2), (5, 5, 4), (-4, 5, -5), (5, -4, -5))),       # times 1/R
        15: (34, 18, [(14, -8, -10), (10, -14, 12), (-14, 14, 12), (0, 2, 2), (-14, -12, 10), (-13, 10, -13), (-8, -12, -12), (10, 14, -12), (14, 12, 14)]),
        16: (42, 22, [(18, 18, -16), (-18, -18, 16), (-14, -14, -16), (0, -7, 7), (18, -18, 16), (14, -14, -16), (0, 4, -4), (-14, 14, 16), (-18, 18, -16), (14, 14, 16)]),
        17: (54, 28, [(-21, -23, 16), (-20, 23, -17), (-21, 17, 22), (12, -24, -14), (-4, 1, 1), (13, 24, -15), (9, 26, 13), (11, -25, 14), (-20, -16, -22), (21, 3, 20), (13, 1, -16)]),
        18: (4, 2, [x for x in product((1, 0, -1), repeat=3) if taxi(x, (0, 0, 0)) == 2])}


def octahedra(e=0):
    """exact covers in dimension 3 again, with the cells of the planes u_j = whole number; the planted error takes away the last copy"""
    out, noticed = [], 0
    for m, (R, r, free) in FREE.items():
        C = units(3, R - r) + (free[:-1] if e else free)
        need(len(set(C)) == m - e, "number of copies")
        count, ok = 0, True
        for s in u_cells([u(c) for c in C], r, -R, R):          # the body: -R < u_j < R
            count += 1
            if not s:
                ok = False
                break
        need(ok or e, m)
        noticed += not ok
        out.append(f"{m} copies, {Fraction(r, R)} ({count} cells)")
    need(noticed < len(FREE), "a copy less")
    return "exact covers in dimension 3: " + "; ".join(out)


def facet_weight(m, P, Q):
    """the weight of the points with u_1 = R, |u_3| <= P, |u_4| <= Q"""
    R, r, table = WEIGHTS[m][:3]
    return sum(w for t, w in table.items() for x in orbit(t) if u(x)[0] == R and abs(u(x)[2]) <= P and abs(u(x)[3]) <= Q)


def dimension3_by_hand(e=0):
    """the tables and the corners in the proofs of Section 3"""
    small = {(1, 1): 3, (1, 3): 5, (1, 5): 8, (3, 3): 9, (3, 5): 12, (5, 5): 15}
    large = {(1, 1): 2, (1, 3): 3, (1, 5): 4, (1, 7): 6, (3, 3): 4, (3, 5): 6, (3, 7): 8, (5, 5): 8, (5, 7): 10, (7, 7): 12 + e}
    for m, table in ((12, small), (13, large)):
        need(all(facet_weight(m, P, Q) == facet_weight(m, Q, P) == w for (P, Q), w in table.items()), "table")
    need(max(facet_weight(12, P, Q) + facet_weight(12, 6 - P, 6 - Q) for P in (1, 3, 5) for Q in (1, 3, 5)) == 18, "two facets, 12 copies")
    need(all(facet_weight(13, P, Q) + facet_weight(13, 8 - P, 8 - Q) + (0 if (P, Q) == (7, 7) else 1 if P + Q == 12 else 2) <= 14
             for P in (1, 3, 5, 7) for Q in (1, 3, 5, 7) if P + Q >= 8), "two facets, 13 copies")
    T = [(1, 1, 1), (4, 4, 1), (4, 1, 4), (1, 4, 4)]
    turned = lambda t, s: tuple(a * b for a, b in zip(s, t))
    need([taxi(turned(t, (-1, -1, 1)), (-2, -2, 2)) for t in T] == [3, 5, 5, 5], "x, y < 0")
    need([taxi(turned(t, (-1, 1, 1)), (-2, 3, 3)) for t in T] == [5, 5, 5, 3], "x < 0 < y")
    section = [(2, 2, 1), (2, 1, 2), (2, 4, 3), (2, 3, 4)]
    need(sorted(section) == sorted(tuple(Fraction(2 * a + b, 3) for a, b in zip(s, t)) for s in T if s[0] == 1 for t in T if t[0] == 4), "section")
    need([y + z - x for x, y, z in T + section + [(1, 3, 3)]] == [1, 1, 1, 7, 1, 1, 5, 5, 5], "the plane y + z - x = 5")
    need([taxi(t, (2, 2, 0)) for t in (T[0], (1, 3, 3), *section)] == [3, 5, 1, 3, 5, 5], "lower piece")
    need([taxi(t, (-2, 3, 3)) for t in ((1, 3, 3), T[3], *section[2:])] == [3, 5, 5, 5], "upper piece")
    L = [(0, 0, 0)] + units(3, 2) + FREE[18][2]
    need(len(L) == 19 and min(taxi(x, y) for x, y in combinations(L, 2)) == 2, "19 points")
    return "Section 3: the tables, the corners of the pieces, the 19 points"


# ---------------------------------------------------------------- Sections 2 and 5: families of centres
WORDS = [tuple(1 - 2 * int(c) for c in w) for w in "00000 00001 00010 01111 11100 10111 11011".split()]


def gain(y, c):
    return sum(abs(a) - abs(a - b) for a, b in zip(y, c))


def codes(e=0):
    """seven words are enough and six are not: K(5, 1) = 7"""
    W = WORDS[e:]
    need(all(any(sum(a != b for a, b in zip(w, p)) <= 1 for w in W) for p in signs(5)), "covering radius 1")
    ball = [sum(1 << q for q in range(32) if bin(p ^ q).count("1") <= 1) for p in range(32)]
    everything = 2 ** 32 - 1

    def fewer(done, left):
        """some uncovered word must get a neighbour"""
        if done == everything:
            return True
        missing = 32 - bin(done).count("1")
        if left * 6 < missing:
            return False
        p = next(p for p in range(32) if not done >> p & 1)
        return any(fewer(done | ball[q], left - 1) for q in range(32) if ball[p] >> q & 1)
    need(not fewer(0, 6) and fewer(0, 7), "K(5,1)")
    return "Section 5: the seven words have covering radius 1; six words are never enough"


def block(kind):
    q = Fraction(1, 4)
    return {4: ([tuple(q * x for x in c) for c in FOUR], Fraction(1, 2)), 6: ([tuple(q * x for x in c) for c in SIXER], Fraction(3, 4)),
            7: ([tuple(map(Fraction, w)) for w in WORDS], Fraction(1))}[kind]


def together(kinds):
    """the rule for adding: blocks of places side by side"""
    parts = [block(k) for k in kinds]
    n, at, C = sum(len(c[0]) for c, a in parts), 0, []
    for c, a in parts:
        w = len(c[0])
        C += [(Fraction(0),) * at + x + (Fraction(0),) * (n - at - w) for x in c]
        at += w
    return C, sum(a for c, a in parts)


TABLE = {4: ((4,), Fraction(1, 2), 3), 6: ((6,), Fraction(3, 4), 4), 7: ((7,), Fraction(1), 7), 10: ((6, 4), Fraction(5, 4), 6),
         11: ((7, 4), Fraction(3, 2), 8), 13: ((7, 6), Fraction(7, 4), 9), 14: ((7, 7), Fraction(2), 10)}


def families(e=0):
    """Table 2: numbers, norms, least dimension, and the gain at 3000 points with total deficit a, some of them with the deficit in few places"""
    rng = random.Random(7)
    for k, (kinds, a, least) in TABLE.items():
        C, reach = together(kinds)
        n = len(C[0])
        fits = lambda d: d >= n and all(sum(map(abs, c)) <= d - a - 1 for c in C) and d - a - 1 >= 1
        need(len(set(C)) == k and reach == a and fits(least) and not fits(least - 1), k)
        steps = int(a * 24)
        for _ in range(3000):
            z, left = [0] * n, steps + 4 * e
            while left:
                i, s = rng.randrange(n), min(left, rng.choice((1, 6, 12, 24)))
                s = min(s, 24 - z[i])
                z[i] += s
                left -= s
            y = [rng.choice((1, -1)) * (1 - Fraction(t, 24)) for t in z]
            need(any(gain(y, c) >= 1 for c in C), (k, y))
    return "Table 2: families for k = 4, 6, 7, 10, 11, 13, 14 with their dimensions, 3000 points each"


def body_points(e=0):
    """random points of the body in the coordinates of the body, for the covers in dimensions 5 to 8"""
    rng, out = random.Random(11), []
    cases = [(d, SIXER, Fraction(1, 4), Fraction(3, 4), Fraction(4 * d - 7, 4 * d - 3)) for d in (4, 5, 6)]
    for d, value in ((5, Fraction(35, 46)), (6, Fraction(45, 56)), (7, Fraction(5, 6)), (8, Fraction(6, 7))):
        t = min(Fraction(2 * d - 3, 11), Fraction(1))
        cases.append((d, WORDS, t, (1 + t) / 2, value))
    for d, C, t, a, value in cases:
        need(1 - 1 / (d - a) == value < Fraction(2 * d - 3, 2 * d - 1), "ratio")
        G = 44 * 4 * 5
        scale = G * (d - a)
        need(scale.denominator == 1, "grid")
        centres = [tuple(int(G * x) for x in c) for c in units(d, 1)] + [tuple(int(G * t * x) for x in c) + (0,) * (d - len(c)) for c in C]
        r = int(scale) - G - e * G // 50
        for _ in range(1500):
            y = [rng.choice((1, -1)) * G * rng.choice((1, 1, 1, Fraction(3, 4), Fraction(1, 2), Fraction(1, 4), 0)) for _ in range(d)]
            n = sum(map(abs, y))
            i = rng.randrange(d)
            y[i] = sign(y[i]) * max(0, abs(y[i]) + int(scale) - n)
            if sum(map(abs, y)) <= scale:
                need(any(taxi(y, c) <= r for c in centres), (d, y))
        out.append(f"d={d} {value}")
    return "covers of the body, random points: " + ", ".join(out)


def free_direction(U, d):
    """a point y with |y_i| <= 1, orthogonal to all u in U, with at most len(U) places not +-1 (proof of Theorem 4)"""
    y = [Fraction(0)] * d
    while True:
        F = [i for i in range(d) if abs(y[i]) < 1]
        A, pivots = [[Fraction(u[i]) for i in F] for u in U], []
        for c in range(len(F)):
            k = next((r for r in range(len(pivots), len(A)) if A[r][c]), None)
            if k is not None:
                r = len(pivots)
                A[r], A[k] = A[k], A[r]
                A[r] = [x / A[r][c] for x in A[r]]
                for j in range(len(A)):
                    if j != r and A[j][c]:
                        A[j] = [x - A[j][c] * z for x, z in zip(A[j], A[r])]
                pivots.append(c)
        rest = [c for c in range(len(F)) if c not in pivots]
        if not rest:
            return y
        v = [Fraction(0)] * len(F)
        v[rest[0]] = Fraction(1)
        for r, c in enumerate(pivots):
            v[c] = -A[r][rest[0]]
        t = min((1 - y[i] if x > 0 else 1 + y[i]) / abs(x) for i, x in zip(F, v) if x)
        for i, x in zip(F, v):
            y[i] += t * x


def lower_bound(e=0):
    """the uncovered point of Theorem 4 for random centres"""
    rng, n = random.Random(3), 0
    for d, k in ((4, 2), (5, 3), (6, 3), (8, 4), (9, 7)):
        for _ in range(60):
            U = [[Fraction(rng.randint(-9, 9), 12) for _ in range(d)] for _ in range(k)]
            y = free_direction(U, d)
            full = [i for i in range(d) if abs(y[i]) == 1]
            N = len(full) + e
            need(N >= d - k, "free places")
            x = [y[i] / N if i in full else Fraction(0) for i in range(d)]
            need(sum(map(abs, x)) == 1 and all(taxi(x, u) >= 1 for u in U), "other centres")
            need(all(taxi(x, v) >= 2 * (1 - Fraction(1, d - k)) for v in units(d, 1)), "vertices")
            n += 1
    return f"Theorem 4: the uncovered point for {n} random choices of the centres"


TESTS = (distances, six_colours, local_faces, chain_map, formula_face3, formula_face4, formula_h4, certificates, control,
         twelve_by_hand, dimension3_by_hand, weights, octahedra, covers, codes, families, body_points, lower_bound)
if __name__ == "__main__":
    for test in TESTS:
        print("ok  ", test(), flush=True)
    caught = 0
    for test in TESTS:
        try:
            test(1)
        except AssertionError:
            caught += 1
        else:
            print("NOT NOTICED: planted error in", test.__name__)
    print(f"planted errors noticed: {caught} of {len(TESTS)}")
    if caught != len(TESTS):
        raise SystemExit("A TEST FAILED")
    print("ALL TESTS PASS")
