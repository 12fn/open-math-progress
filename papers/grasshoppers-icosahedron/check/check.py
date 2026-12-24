"""Checks the two lists of jumps, and tests the steps of the proofs. Exact whole numbers only, standard library only.
Shares no code with replay.py. A number a + b*phi is a pair (a, b), a point is a triple of such pairs.
Tests are repeated with planted errors, which they have to notice."""
import os
import random
import re
import sys
from collections import Counter
from itertools import combinations, permutations, product

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")


def need(ok, what):
    if not ok:
        print("TEST FAILED:", what)
        sys.exit(1)


# ---------------------------------------------------------------- numbers a + b*phi and points
def times(x, y):
    return x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1]


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(c, v):
    return tuple(times(c, x) for x in v)


def add(u, v):
    return tuple(plus(x, y) for x, y in zip(u, v))


def sub(u, v):
    return tuple((x[0] - y[0], x[1] - y[1]) for x, y in zip(u, v))


def dot(u, v):
    s = (0, 0)
    for x, y in zip(u, v):
        s = plus(s, times(x, y))
    return s


def positive(x):
    """Is a + b*phi > 0? It is (s + b sqrt 5)/2 with s = 2a + b."""
    s, b = 2 * x[0] + x[1], x[1]
    if s >= 0 and b >= 0:
        return (s, b) != (0, 0)
    if s <= 0 and b <= 0:
        return False
    return (s * s > 5 * b * b) == (s > 0)


ONE, PHI, INV = (1, 0), (0, 1), (-1, 1)
POWER = [ONE]
for _ in range(12):
    POWER.append(times(POWER[-1], PHI))
need(times(PHI, INV) == ONE and POWER[3] == (1, 2) and POWER[6] == (5, 8), "powers of phi")


def neg(x):
    return -x[0], -x[1]


# ---------------------------------------------------------------- the two solids, from their usual description
def turns(v):
    return [v, v[1:] + v[:1], v[2:] + v[:2]]


O = (0, 0)
ICO = {w for s in (ONE, neg(ONE)) for t in (PHI, neg(PHI)) for w in turns((O, s, t))}
DOD = {w for s in (PHI, neg(PHI)) for t in (INV, neg(INV)) for w in turns((O, s, t))} | set(product((ONE, neg(ONE)), repeat=3))
SIDE2 = {"icosahedron": (4, 0), "dodecahedron": times((4, 0), times(INV, INV))}     # squared edge
SOLID = {"icosahedron": ICO, "dodecahedron": DOD}
NEXT = {"icosahedron": 5, "dodecahedron": 3}
EDGES = {}
for name, V in SOLID.items():
    need(len(V) == {"icosahedron": 12, "dodecahedron": 20}[name], name + ": number of vertices")
    need(len({dot(v, v) for v in V}) == 1, name + ": vertices on a sphere")
    e = EDGES[name] = {v: [w for w in V if dot(sub(v, w), sub(v, w)) == SIDE2[name]] for v in V}
    need(all(len(x) == NEXT[name] for x in e.values()), name + ": neighbours")
    for v, w in combinations(V, 2):
        d = dot(sub(v, w), sub(v, w))
        need(w in e[v] or positive(sub((d,), (SIDE2[name],))[0]), name + ": edges are the shortest distances")

# ---------------------------------------------------------------- 1. the lists of jumps
NUMBER = {"0": O, "1": ONE, "-1": neg(ONE), "p": PHI, "-p": neg(PHI), "q": INV, "-q": neg(INV)}


def read(name):
    text = open(os.path.join(root, "lists", name + ".txt"), encoding="utf-8").read()
    start = {int(a): tuple(NUMBER[c] for c in b.split()) for a, b in re.findall(r"^vertex (\d+) (.*)$", text, re.M)}
    return [start[i] for i in range(len(start))], [(int(a), int(b)) for a, b in re.findall(r"^jump (\d+) (\d+)$", text, re.M)]


def play(start, jumps):
    """The end, and the number of landings on a place where another grasshopper sits."""
    now, meet = list(start), 0
    for i, j in jumps:
        if i == j or not (0 <= i < len(now) and 0 <= j < len(now)):
            return None, 0
        now[i] = tuple((2 * c - a, 2 * d - b) for (a, b), (c, d) in zip(now[i], now[j]))
        meet += now.count(now[i]) > 1
    return now, meet


def right(start, jumps, k):
    return play(start, jumps)[0] == [add(scale(POWER[k], sub(v, start[0])), start[0]) for v in start]


START = {}
for name in SOLID:
    start, jumps = read(name)
    START[name] = start
    need(set(start) == SOLID[name] and len(start) == len(SOLID[name]), name + ": the start is not the set of vertices")
    need(right(start, jumps, 3), name + ": the end is not the start enlarged by phi^3 about vertex 0")
    end, meet = play(start, jumps)
    need(all(dot(sub(end[i], end[j]), sub(end[i], end[j])) == times(POWER[6], dot(sub(start[i], start[j]), sub(start[i], start[j])))
             for i in range(len(start)) for j in range(i)), name + ": distances")
    need(all(i != 0 for i, j in jumps), name + ": grasshopper 0 jumps")
    need(meet == 0, name + ": landing on an occupied place")
    bad = 0
    for n, (i, j) in enumerate(jumps):          # planted errors: a jump left out, turned round, or with another target
        for new in ([], [(j, i)], [(i, (j + 1) % len(start))], [(i, j), (i, j)]):
            need(not right(start, jumps[:n] + new + jumps[n + 1:], 3), name + ": a planted error was not noticed")
            bad += 1
    need(not any(right(start, jumps, k) for k in (0, 1, 2, 4, 5, 6)), name + ": wrong factor not noticed")
    print(f"{name}: {len(jumps)} jumps lead to the start enlarged by phi^3 = 2 + sqrt 5 about vertex 0; vertex 0 never jumps;",
          f"no landing on an occupied place; {bad} planted errors noticed")


# ---------------------------------------------------------------- 2. pentagons and the lattice
def in_lattice(v):
    """Lemma 4: v mod 2 is a multiple of (1, w^2, w) over the field with four elements {0, 1, w, w^2}."""
    f = tuple((a % 2, b % 2) for a, b in v)
    return f in {tuple((a % 2, b % 2) for a, b in scale(c, (ONE, (1, 1), PHI))) for c in ((0, 0), ONE, PHI, (1, 1))}


def coordinates(v):
    """Whole coordinates of a lattice vector for the basis g, phi g, 2e2, 2 phi e2, 2e3, 2 phi e3, g = (1, phi^2, phi)."""
    x = v[0]
    r = sub(v, scale(x, (ONE, POWER[2], PHI)))
    c = [*x, *r[1], *r[2]]
    if r[0] != O or any(t % 2 for t in c[2:]):
        return None
    return c[:2] + [t // 2 for t in c[2:]]


def index(rows):
    """Index in Z^6 of the group generated by the rows (0 if infinite), by Euclid's algorithm."""
    rows, d = [list(r) for r in rows], 1
    for c in range(6):
        while True:
            live = [r for r in rows if r[c]]
            if not live:
                return 0
            p = min(live, key=lambda r: abs(r[c]))
            if len(live) == 1:
                break
            for r in live:
                if r is not p:
                    q = r[c] // p[c]
                    r[:] = [a - q * b for a, b in zip(r, p)]
        d *= abs(p[c])
        rows.remove(p)
    return d


for v in product([(a, b) for a in range(2) for b in range(2)], repeat=3):
    need((coordinates(v) is not None) == in_lattice(v), "the two descriptions of the lattice")
for name, V in SOLID.items():
    e = EDGES[name]
    diagonals = {sub(a, b) for a in V for b in V if a != b}
    need(all(scale(PHI, sub(w, v)) in diagonals for v in V for w in e[v]), name + ": phi times an edge is a diagonal")
    seen, new = set(), [next(iter(V))]
    while new:
        v = new.pop()
        if v not in seen:
            seen.add(v)
            new += e[v]
    need(seen == V, name + ": the graph of the edges is connected")
    gens = [coordinates(sub(w, v)) for v in V for w in e[v]]
    need(None not in gens and index(gens) == 1, name + ": the edges generate the lattice")
    need(index([[2 * x for x in g] for g in gens]) == 64, name + ": the index is not computed properly")
    need(not any(in_lattice(v) for v in V), name + ": a vertex lies in the lattice")
print("lattice: for both solids the edge vectors generate exactly the lattice of Lemma 4; phi times an edge vector is a diagonal")


# ---------------------------------------------------------------- 3. classes modulo 2L
def cls(v):
    return tuple(t % 2 for t in coordinates(v))


def xor(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def times_phi(c):                               # on L/2L, in the coordinates above
    return tuple(t for i in (0, 2, 4) for t in (c[i + 1], c[i] ^ c[i + 1]))


ALL = list(product((0, 1), repeat=6))
for name, start in START.items():
    C = [cls(sub(v, start[0])) for v in start]
    need(len(set(C)) == len(C), name + ": two vertices in one class")
    z = {cls(scale((2, 0), v)) for v in start}
    need(len(z) == 1 and (0,) * 6 not in z, name + ": the class z")
    z = z.pop()
    need({s for s in ALL if {xor(c, s) for c in C} == set(C)} == {(0,) * 6, z}, name + ": translations that keep the classes")
    pairs = Counter(xor(a, b) for a, b in combinations(C, 2))
    need(pairs.pop(z) == len(C) // 2 and max(pairs.values()) == {"icosahedron": 2, "dodecahedron": 4}[name], name + ": pairs")
    allowed, D, central = [], set(C), []
    for k in range(1, 13):
        D = {times_phi(c) for c in D}
        n = sum({xor(c, s) for c in D} == set(C) for s in ALL)
        need(n == (2 if k % 3 == 0 else 0), name + ": translations for phi^k")
        if n:
            allowed.append(k)
        move = sub(scale(POWER[k], start[0]), start[0])         # centre of the solid fixed: v -> phi^k v
        if in_lattice(move) and {xor(c, cls(move)) for c in D} == set(C):
            central.append(k)
    need(allowed == [3, 6, 9, 12] and central == [6, 12], name + ": exponents")
    print(f"{name}: {len(C)} classes modulo 2L; z is the difference of {len(C) // 2} pairs, any other class of at most {max(pairs.values())};",
          f"phi^k with 1 <= k <= 12 is possible for k = {allowed}, with the centre fixed for k = {central}")

# ---------------------------------------------------------------- 4. the group of Lemma 5, without the list of finite groups
# Such a map takes 2e1, 2e2, 2e3 to lattice vectors r1, r2, r3 of squared length 4, at right angles. All numbers x that occur
# have |x| <= 2 and |x'| <= 2 for the conjugate x', so |b| = |x - x'|/sqrt 5 < 2 and |a| <= 3 for x = a + b*phi.
small = [x for x in product(range(-4, 5), range(-3, 4)) if not positive(sub((times(x, x),), ((4, 0),))[0])
         and not positive(sub((times((x[0] + x[1], -x[1]), (x[0] + x[1], -x[1])),), ((4, 0),))[0])]
length2 = [v for v in product(small, repeat=3) if dot(v, v) == (4, 0) and in_lattice(v)]
group = 0
for r in permutations(length2, 3):
    if dot(r[0], r[1]) == dot(r[0], r[2]) == dot(r[1], r[2]) == O:
        def image(v):                           # twice the image of v
            return add(add(scale(v[0], r[0]), scale(v[1], r[1])), scale(v[2], r[2]))
        g = image((ONE, POWER[2], PHI))
        if all(t % 2 == 0 for x in g for t in x) and in_lattice(tuple((a // 2, b // 2) for a, b in g)):
            group += 1
            for V in SOLID.values():
                need({image(v) for v in V} == {scale((2, 0), v) for v in V}, "a map of the lattice does not keep the solid")
need(group == 120, "number of orthogonal maps of the lattice")
print(f"group: exactly {group} orthogonal maps keep the lattice, and each of them keeps both solids")


# ---------------------------------------------------------------- 5. the proof of Theorem 1 as an algorithm
def construct(start):
    n = len(start) - 1
    P = [coordinates(sub(v, start[0])) for v in start[1:]]                      # list of columns
    U = [[int(i == j) for i in range(n)] for j in range(n)]                     # columns of U, with P0 U = P
    W = [[int(i == j) for i in range(n)] for j in range(n)]                     # rows of the inverse of U

    def op(i, j, q):                                                            # column i minus q times column j
        P[i] = [a - q * b for a, b in zip(P[i], P[j])]
        U[i] = [a - q * b for a, b in zip(U[i], U[j])]
        W[j] = [a + q * b for a, b in zip(W[j], W[i])]

    for r in range(6):                          # bring P to the form (I, 0)
        while True:
            live = [i for i in range(r, n) if P[i][r]]
            p = min(live, key=lambda i: abs(P[i][r]))
            if len(live) == 1:
                break
            for i in live:
                if i != p:
                    op(i, p, P[i][r] // P[p][r])
        for M in (P, U, W):
            M[r], M[p] = M[p], M[r]
        if P[r][r] < 0:
            for M in (P, U, W):
                M[r] = [-a for a in M[r]]
        need(P[r][r] == 1, "the vectors generate the lattice")
        for i in range(n):
            if i != r:
                op(i, r, P[i][r])
    # A = U D U^-1, D = multiplication by 1 + 2 phi on the first six coordinates, identity on the others
    D = [list(w) for w in W]
    for i in (0, 2, 4):
        D[i], D[i + 1] = [a + 2 * b for a, b in zip(W[i], W[i + 1])], [2 * a + 3 * b for a, b in zip(W[i], W[i + 1])]
    A = [[sum(U[m][i] * D[m][j] for m in range(n)) for i in range(n)] for j in range(n)]
    need(all((A[j][i] - (i == j)) % 2 == 0 for i in range(n) for j in range(n)), "A = I modulo 2")
    return A


def factor(A):
    """Lemma 3: writes A (list of columns) as a product of elementary involutions, by column operations."""
    A, n, done = [list(c) for c in A], len(A), []

    def jump(i, j):                             # A times the elementary involution; j = 0 is the fixed piece
        A[i - 1] = [2 * b - a for a, b in zip(A[i - 1], A[j - 1] if j else [0] * n)]
        done.append((i, j))

    for r in range(n - 1, -1, -1):
        while True:
            live = [i for i in range(r + 1) if A[i][r]]
            i, j = max(live, key=lambda i: abs(A[i][r])), min(live, key=lambda i: abs(A[i][r]))
            if abs(A[i][r]) == abs(A[j][r]):
                break
            for pair in ([(i + 1, j + 1), (i + 1, 0)] if (A[i][r] > 0) == (A[j][r] > 0) else [(i + 1, 0), (i + 1, j + 1)]):
                jump(*pair)
        if live != [r] or abs(A[r][r]) != 1:
            return None                         # A does not satisfy the conditions
        if A[r][r] < 0:
            jump(r + 1, 0)
    for r in range(n):                          # now A is triangular with ones; clear the rest
        for i in range(r + 1, n):
            while A[i][r]:
                for pair in ([(i + 1, r + 1), (i + 1, 0)] if A[i][r] > 0 else [(i + 1, 0), (i + 1, r + 1)]):
                    jump(*pair)
    need(A == [[int(i == j) for i in range(n)] for j in range(n)], "the reduction does not end with the identity")
    return done[::-1]


for name, start in START.items():
    A = construct(start)
    J = factor(A)
    need(J is not None and right(start, J, 3), name + ": the construction in the proof")
    bad = [list(c) for c in A]
    bad[0][0] += 2                              # planted error
    K = factor(bad)
    need(K is None or not right(start, K, 3), name + ": planted error in A not noticed")
    print(f"{name}: the matrix A of the proof of Theorem 1, reduced as in Lemma 3, gives {len(J)} jumps to the same end")
rng = random.Random(1)
for _ in range(200):                            # Lemma 3 on random products of elementary involutions
    n = rng.randint(1, 5)
    A = [[int(i == j) for i in range(n)] for j in range(n)]

    def run(A, J):
        for i, j in J:
            A[i - 1] = [2 * b - a for a, b in zip(A[i - 1], A[j - 1] if j else [0] * n)]
        return A
    for _ in range(12):
        i, j = rng.randint(1, n), rng.randint(0, n)
        if i != j:
            run(A, [(i, j)])
    J = factor(A)
    need(J is not None and run([[int(i == j) for i in range(n)] for j in range(n)], J) == A, "Lemma 3")
need(factor([[1, 0], [0, 3]]) is None and factor([[3, 0], [0, 1]]) is None, "Lemma 3: determinant 3 not noticed")
print("Lemma 3: 200 random matrices are written as products of elementary involutions; planted errors noticed")


# ---------------------------------------------------------------- 6. three grasshoppers on a line; the regular pentagon
def line(x):
    return (x, O, O)


need(play([line(O), line(ONE), line(PHI)], [(1, 0), (1, 2), (2, 1)])[0] == [line(O), line(POWER[3]), line(POWER[4])], "three on a line")


def zeta(i, v=(1, 0, 0, 0)):                    # zeta^i v in Z[zeta], basis 1, zeta, zeta^2, zeta^3
    for _ in range(i % 5):
        v = (-v[3], v[0] - v[3], v[1] - v[3], v[2] - v[3])
    return v


def zmul(u, v):
    return tuple(sum(u[i] * zeta(i, v)[m] for i in range(4)) for m in range(4))


def conj(v):
    return tuple(sum(v[i] * zeta(-i)[m] for i in range(4)) for m in range(4))


zphi = tuple(-a - b for a, b in zip(zeta(2), zeta(3)))
need(zmul(zphi, zphi) == tuple(a + b for a, b in zip(zphi, zeta(0))), "phi in Z[zeta]")
five = [zeta(i) for i in range(5)]


def pentagon(J):
    now = list(five)
    for i, j in J:
        now[i] = tuple(2 * b - a for a, b in zip(now[i], now[j]))
    return now


def norms(w):                                   # sorted squared distances
    d = [tuple(a - b for a, b in zip(x, y)) for x, y in combinations(w, 2)]
    return sorted(zmul(x, conj(x)) for x in d)


J14 = [(int(a), int(b)) for a, b in "40 43 20 32 41 12 13 31 23 13 30 24 14 40".split()]
p6 = (1, 0, 0, 0)
for _ in range(6):
    p6 = zmul(p6, zphi)
goal = sorted(zmul(p6, x) for x in norms(five))
need(norms(pentagon(J14)) == goal, "the 14 jumps of Pach and Tardos")
need(norms(pentagon(J14[1:])) != goal, "planted error in the 14 jumps")
mod2 = {tuple(t % 2 for t in x) for x in five}
fit, D = [], set(mod2)
for k in range(1, 13):
    D = {tuple(t % 2 for t in zmul(zphi, x)) for x in D}
    if any({xor(c, s) for c in D} == mod2 for s in product((0, 1), repeat=4)):
        fit.append(k)
need(fit == [3, 6, 9, 12], "pentagon: exponents")
print("small cases: three grasshoppers on a line, 3 jumps; regular pentagon, the 14 jumps of Pach and Tardos give phi^3,",
      f"and phi^k with 1 <= k <= 12 is possible for k = {fit}")


# ---------------------------------------------------------------- 7. the tables in the README and in the paper
def tables(text, name, mark):
    part = text.split(mark[0] % name, 1)[1].split(mark[1], 1)[0]
    part = part.replace("\\ph", "p").replace("\\iv", "q").replace("&", "").replace("$", "")
    start = {int(a): tuple(NUMBER[c.strip()] for c in b.split(",")) for a, b in re.findall(r"(\d+)\s*=\s*\(([^)]*)\)", part)}
    jumps = [(int(a), int(b)) for a, b in re.findall(r"(\d+)(?: over |/)(\d+)", part)]
    return [start.get(i) for i in range(len(start))], jumps


for path, mark in (("README.md", ("<!-- list %s -->", "<!-- end of list -->")), ("paper/paper.tex", ("%% list %s\n", "% end of list"))):
    text = open(os.path.join(root, path), encoding="utf-8").read()
    for name in SOLID:
        need(tables(text, name, mark) == read(name), f"{path}: the table for the {name} differs from the list")
        start, jumps = read(name)
        need(tables(text, name, mark) != (start, jumps[1:] + jumps[:1]), "planted error in a table")
print("tables: README.md and paper/paper.tex contain the same positions and jumps as the lists")
print("ALL TESTS PASS")
