"""Checks for the page on Goldberg polyhedra on a sphere. Standard library only. The references are to PROOF.md."""
import csv
import math
import sys
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

import goldberg

EPS = 1e-9
TYPES = [(m, n) for T in range(1, 50) for m in range(8) for n in range(m + 1) if m * m + m * n + n * n == T]


def need(ok, words):
    if not ok:
        print("ERROR:", words)
        sys.exit(1)


def sub(a, b):
    return tuple(p - q for p, q in zip(a, b))


def dot(a, b):
    return sum(p * q for p, q in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


# ---------------------------------------------------------------- 1. the example by hand: octahedral type (2,0)
P = set(product((3, -3), repeat=3)) | {q for s in product((1, -1), repeat=3)
                                       for q in permutations((s[0], s[1], 5 * s[2]))}
need(len(P) == 32 and all(dot(p, p) == 27 for p in P), "example: 32 points at distance sqrt(27)")
normals = [(q, 5) for q in product((-1, 0, 1), repeat=3) if dot(q, q) == 1] \
        + [(q, 6) for q in product((-1, 0, 1), repeat=3) if dot(q, q) == 2]
faces = [frozenset(p for p in P if dot(p, q) == c) for q, c in normals]
need(all(dot(p, q) <= c for p in P for q, c in normals), "example: all points on one side of each face")
edges = {f & g for f, g in combinations(faces, 2) if len(f & g) == 2}
need(Counter(map(len, faces)) == {4: 6, 6: 12} and len(edges) == 48 and 32 - 48 + 18 == 2, "example: faces and edges")
need(Counter(dot(sub(*e), sub(*e)) for e in edges) == {4: 24, 12: 24}, "example: edge lengths 2 and 2 sqrt 3")
print("1. Example: 32 points, 6 squares and 12 hexagons, edges 2 (24 times) and 2 sqrt 3 (24 times), exact")


# ---------------------------------------------------------------- 2. icosahedral and octahedral graphs, Lemmas 1 and 2
def rotations(kind):
    """Rotations of the solid as permutations of its corners."""
    F = [f[i:] + f[:i] for f in goldberg.SOLID[kind] for i in range(3)]
    out = []
    for target in F:
        g = dict(zip(F[0], target))
        third = {(a, b): c for a, b, c in F}
        while len(g) < len(goldberg.CORNERS[kind]):
            for (a, b), c in third.items():
                if a in g and b in g:
                    g[c] = third[g[a], g[b]]
        out.append(g)
    return out


def orbits(things, group):
    seen, k = set(), 0
    for t in things:
        if t not in seen:
            k += 1
            seen |= {act(g, t) for g in group}
    return k


def act(g, t):                                      # t: a dual point, or a set of dual points
    return frozenset(act(g, x) if isinstance(x, frozenset) else (g[x[0]], x[1]) for x in t)


for kind, small, k in (("I", 5, 12), ("O", 4, 6)):
    group = rotations(kind)
    need(len(group) == {"I": 60, "O": 24}[kind], "size of the rotation group")
    for m, n in TYPES:
        nb, T = goldberg.triangulation(kind, m, n)
        N, E = len(nb), sum(map(len, nb.values())) // 2
        cyc = goldberg.three_cycles(nb)
        need(N == (k - 2) * T + 2 and E == 3 * N - 6, f"{kind}({m},{n}): numbers of points and edges")
        need(Counter(map(len, nb.values())) == ({small: k, 6: N - k} if T > 1 else {small: k}), "degrees")
        need(len(cyc) == 2 * N - 4, f"{kind}({m},{n}): there is a 3-cycle that is not a face")
        need(T == 1 or not any(len(nb[u]) < 6 and len(nb[v]) < 6 for u in nb for v in nb[u]), "small faces touch")
        if T <= 21:
            e_orb = orbits({frozenset((u, v)) for u in nb for v in nb[u]}, group)
            v_orb = orbits({frozenset(c) for c in cyc}, group)
            need(e_orb == (T + 1) // 2 and v_orb == (T + 2) // 3, f"{kind}({m},{n}): numbers of orbits")
            need((e_orb > v_orb) == (T not in (1, 4)), "free parameters")
print(f"2. Icosahedral and octahedral types with T <= 49 ({len(TYPES)} each): every 3-cycle of the dual graph is a face")
print("   T <= 21: the numbers of orbits of edges and corners are as stated; equal only for T = 1 and 4")
glued = [(0, 1), (1, 2), (0, 2)] + [(a, b) for s in (3, 6) for a, b in
                                    [(s, s + 1), (s + 1, s + 2), (s, s + 2)] + [(i, s + j) for i in range(3)
                                                                                for j in range(3) if i != j]]
nb = defaultdict(set)
for a, b in glued:
    nb[a].add(b), nb[b].add(a)
need(Counter(map(len, nb.values())) == {6: 3, 4: 6} and len(goldberg.three_cycles(nb)) == 2 * 9 - 4 + 1, "glued")
print("   The condition in Lemma 2 is needed: two octahedra glued along a face have one 3-cycle too many")

# ---------------------------------------------------------------- 3. tetrahedral types, Sections 4 and 5
STEPS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
for m, n in TYPES:
    T = m * m + m * n + n * n

    def cls(p):                                     # smallest member of the class of p under x -> +-x + 2 lambda
        best = None
        for s in (1, -1):
            x, y = s * p[0], s * p[1]
            u, v = x * (m + n) + y * n, y * m - x * n
            u, v = u // (2 * T), v // (2 * T)       # x = (u + ..) 2(m, n) + (v + ..) 2(-n, m + n)
            q = (x - 2 * u * m + 2 * v * n, y - 2 * u * n - 2 * v * (m + n))
            best = q if best is None or q < best else best
        return best
    pts = {cls((i, j)) for i in range(2 * (m + n) + 1) for j in range(2 * (m + n) + 1)}
    nb = {p: {cls((p[0] + a, p[1] + b)) for a, b in STEPS} for p in pts}
    N, cone = len(pts), {cls((0, 0)), cls((m, n)), cls((-n, m + n)), cls((m - n, m + 2 * n))}
    need(N == 2 * T + 2 and all(p not in nb[p] and len(nb[p]) == (3 if p in cone else 6) for p in pts), "T: points")
    other, _ = goldberg.triangulation("T", m, n)
    if T == 1:
        continue
    cyc = {frozenset(c) for c in goldberg.three_cycles(nb)}
    links = {frozenset(nb[c]) for c in cone}
    need(len(cyc) == 4 * T + 4 and links <= cyc, f"T({m},{n}): 3-cycles")
    need(len(goldberg.three_cycles(other)) == 4 * T + 4 and len(other) == N, f"T({m},{n}): second construction")
    F = cyc - links
    need(all(sum(e <= f for f in F) == 2 for e in {frozenset((u, v)) for u in nb for v in nb[u]}), "T: faces")
    edge = {frozenset((u, v)) for u in nb for v in nb[u]}
    if T == 4:
        cut = [{frozenset(e) for e in combinations(t, 2)} for t in links]
        rest = [f for f in F if not f & cone]
        need(len(rest) == 4 and len(set().union(*cut)) == 12, "(2,0): twelve joining edges")
        need(all(sum(frozenset(e) in c for c in cut) == 1 for f in rest for e in combinations(f, 2)), "(2,0)")
    if T >= 7:
        d = goldberg.deflection(nb, [tuple(f) for f in F])
        need(set(d) <= edge and all(sum(d[frozenset(e)] for e in combinations(f, 2)) == 0 for f in F), "d: corners")
        need(all(sum(d[frozenset(e)] for e in combinations(t, 2)) == 6 for t in links), "d: triangles")
print("3. Tetrahedral types with 3 <= T <= 49: 3-cycles are the faces and the four links; for T >= 7 the numbers d work")
print("   Type (2,0): the 12 joining edges are the edges at the four other corners")


# ---------------------------------------------------------------- 4. coordinates
def polyhedron(X, adj, name):
    """Corners and neighbours only are given: finds the faces, checks everything, returns lengths and symmetries."""
    n = len(X)
    need(all(len(set(a)) == 3 and all(i in adj[j] for j in a) for i, a in enumerate(adj)), name + ": neighbours")
    need(max(abs(dot(x, x) - 1) for x in X) < EPS, name + ": a corner is not on the sphere")
    found, flat, depth = set(), 0, 9
    for v in range(n):
        for a, b in combinations(adj[v], 2):
            q = cross(sub(X[a], X[v]), sub(X[b], X[v]))
            r = math.sqrt(dot(q, q))
            q = tuple(t / r for t in q)
            c = dot(q, X[v])
            q, c = (q, c) if c > 0 else (tuple(-t for t in q), -c)
            h = [dot(q, x) - c for x in X]
            f = frozenset(i for i in range(n) if abs(h[i]) < 1e-6)
            flat = max(flat, max(abs(h[i]) for i in f))
            depth = min(depth, min(-h[i] for i in range(n) if i not in f))
            found.add(f)
    need(flat < EPS, name + ": a face is not flat")
    need(depth > 1e-3, name + ": not convex")
    E = {frozenset((i, j)) for i in range(n) for j in adj[i]}
    need(n - len(E) + len(found) == 2 and all(sum(e <= f for f in found) == 2 for e in E), name + ": faces")
    length = Counter(round(math.dist(*(X[i] for i in e)), 8) for e in E)
    # rotations and reflections: they are fixed by the images of a corner and two of its neighbours
    B = [X[0], X[adj[0][0]], X[adj[0][1]]]
    D = goldberg.det(*B)
    dual = [tuple(t / D for t in cross(B[1], B[2])), tuple(t / D for t in cross(B[2], B[0])),
            tuple(t / D for t in cross(B[0], B[1]))]
    key = defaultdict(list)
    for x in X:
        key[round(x[0], 2)].append(x)

    def there(y):
        return any(math.dist(x, y) < EPS for k in (-0.01, 0, 0.01) for x in key.get(round(round(y[0], 2) + k, 2), ()))
    turns = mirrors = 0
    for v in range(n):
        for a, b in permutations(adj[v], 2):
            C = [X[v], X[a], X[b]]
            if any(abs(dot(C[i], C[j]) - dot(B[i], B[j])) > EPS for i, j in ((0, 1), (0, 2), (1, 2))):
                continue
            if all(there(tuple(sum(dot(dual[i], x) * C[i][k] for i in range(3)) for k in range(3))) for x in X):
                turns, mirrors = (turns + 1, mirrors) if goldberg.det(*C) * D > 0 else (turns, mirrors + 1)
    print(f"   {name}: {n} corners, faces {dict(sorted(Counter(map(len, found)).items()))},"
          f" rotations {turns}, reflections {mirrors}, other corners at least {depth:.3f} below each face")
    print("      edges:", ", ".join(f"{x:.7f} ({k} times)" for x, k in sorted(length.items())))
    return found, turns, mirrors, sorted(length.items())


print("4. Coordinates. Every polyhedron below has flat faces and corners on the unit sphere up to 1e-9 and is convex")
with open("gp21.csv", encoding="utf-8") as f:
    rows = list(csv.DictReader(f))
need([int(r["corner"]) for r in rows] == list(range(1, 141)), "gp21.csv: 140 corners")
X = [tuple(float(r[c]) for c in "xyz") for r in rows]
adj = [[int(r["neighbour%d" % i]) - 1 for i in (1, 2, 3)] for r in rows]
found, turns, mirrors, gp21 = polyhedron(X, adj, "gp21.csv, icosahedral (2,1)")
need((turns, mirrors, len(gp21)) == (60, 0, 2), "gp21.csv: symmetries or edge lengths")
need(Counter(map(len, found)) == {5: 12, 6: 60}, "gp21.csv: faces")
need(all((rows[i]["in_small_face"] == "yes") == any(i in f for f in found if len(f) == 5) for i in range(140)), "csv")
short = {e for e in (frozenset((i, j)) for i in range(140) for j in adj[i]) if any(e <= f for f in found if len(f) == 5)}
need(all((math.dist(*(X[i] for i in e)) < 0.25) == (e in short) for e in (frozenset((i, j)) for i in range(140)
     for j in adj[i])), "gp21.csv: the short edges are the edges of the pentagons")
# the type is (2,1) and not (1,2): two steps straight on from a pentagon, 60 degrees to the left, one step
mid = {f: tuple(sum(X[i][k] for i in f) for k in range(3)) for f in found}


def onward(f, e, left):
    """Cross the edge e of the face f; the edge of the new face opposite to e, or the next one to the left of it."""
    g = next(g for g in found if e <= g and g != f)
    side = sorted((h for h in combinations(g, 2) if h[1] in adj[h[0]]),
                  key=lambda h: math.dist(tuple(X[h[0]][k] + X[h[1]][k] for k in range(3)),
                                          tuple(sum(X[i][k] for i in e) for k in range(3))))
    ahead = side[-1]
    if left:
        ahead = next(h for h in side[3:5] if goldberg.det(mid[f], mid[g], tuple(X[h[0]][k] + X[h[1]][k]
                                                                                for k in range(3))) > 0)
    return g, frozenset(ahead)


for f in (f for f in found if len(f) == 5):
    for e in (e for e in short if e <= f):
        g, e1 = onward(f, e, False)
        g, e2 = onward(g, e1, True)
        need(len(next(h for h in found if e2 <= h and h != g)) == 5, "gp21.csv: the type is not (2,1)")
got = {}
for kind, m, n, sym in (("I", 2, 1, (60, 0)), ("I", 3, 0, (60, 60)), ("O", 2, 1, (24, 0)), ("T", 2, 1, (12, 0)),
                        ("T", 3, 0, (12, 12))):
    Y, nbr, _ = goldberg.realise(kind, m, n)
    _, turns, mirrors, got[kind, m, n] = polyhedron(Y, nbr, f"goldberg.py, {kind}({m},{n})")
    need((turns, mirrors) == sym, "symmetries")
need(got["I", 2, 1] == gp21, "goldberg.py and gp21.csv give different edges")


# ---------------------------------------------------------------- 5. type (2,1) from one equation, Section 6
def lengths(k):
    """k = 5 or 4: number of sides of the small face. Bisection for the angle eta."""
    def parts(eta):
        half_s = math.acos(min(1, 2 * math.cos(eta) / math.sqrt(3)))
        rest = math.pi - 5 * eta
        rho = math.acos(min(1, 1 / (math.sqrt(3) * math.tan(eta))))
        half_t = math.asin(math.sin(rho) * math.sin(rest))
        phi = math.atan2(1, math.cos(rho) * math.tan(rest))
        psi = math.asin(math.cos(math.pi / k) / math.cos(half_t))
        return phi + psi - 2 * math.pi / 3, 2 * math.sin(half_s), 2 * math.sin(half_t)
    lo, hi = math.pi / 6, math.pi / 5
    need(parts(lo)[0] < 0 < parts(hi)[0], "one equation: signs at the ends")
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if parts(mid)[0] < 0 else (lo, mid)
    return math.degrees(lo), *parts(lo)[1:]


print("5. Type (2,1) from one equation")
for k, name, want in ((5, "icosahedral", gp21), (4, "octahedral", got["O", 2, 1])):
    eta, s, t = lengths(k)
    need(abs(s - want[1][0]) < 2e-8 and abs(t - want[0][0]) < 2e-8, name + ": lengths do not agree with Part 4")
    print(f"   {name}: eta = {eta:.7f} degrees, long edges {s:.9f}, short edges {t:.9f}")
print("ALL CHECKS PASS")
