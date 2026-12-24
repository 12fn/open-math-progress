"""Exact checks for the paper: the reduction for d <= 6 and every finite step of the proof. Whole numbers only, standard library only.
Every test runs a second time with a planted error (e = 1) and must then fail."""
import random
from itertools import combinations, permutations, product

COLOURS = (1, 2, 3, 4)


def need(ok, what):
    if not ok:
        raise AssertionError(what)


# ---------------------------------------------------------------- the covering and the graphs (Section 2)
def taxi(x, y):
    return sum(abs(a - b) for a, b in zip(x, y))


def corners(d):
    return list(product((-1, 1), repeat=d))


def vertices(d, size):
    return [tuple(s * size if i == j else 0 for i in range(d)) for j in range(d) for s in (1, -1)]


def adjacent_G(p, q):
    return sum(a == b for a, b in zip(p, q)) <= 1


def adjacent_H(v, w):
    same = [i for i, (a, b) in enumerate(zip(v[0], w[0])) if a == b]
    return len(same) <= 1 or len(same) == 2 and set(same) == {v[1], w[1]}


def by_hand(e=0):
    """the examples in README.md, in units of 1/6; ratio r means r/6"""
    d2 = vertices(2, 6) + [(3 * a, 3 * b) for a, b in corners(2)] + [(0, 0)]
    need(len(d2) == 9 and all(taxi(x, y) >= 6 + e for x, y in combinations(d2, 2)), "nine points of the diamond")
    face = [tuple(2 * a for a in p) for p in corners(3)]
    need(all(taxi(v, x) >= 8 for v in vertices(3, 6) for x in face), "vertex and face centre")
    near = [set(s) for k in (2, 3) for s in combinations(face, k) if all(taxi(x, y) < 8 for x, y in combinations(s, 2))]
    need(len(near) == 12 and all(len(s) == 2 for s in near), "at most two face centres")
    return "the diamond and the octahedron by hand"


def reduction_3(e=0):
    """all lengths times d, and 2 * ratio * d = 2(d-1)"""
    for d in range(2, 7):
        P, far = corners(d), 2 * (d - 1)
        need(all(taxi(v, p) >= far + e for v in vertices(d, d) for p in P), f"d={d}: vertex and point")
        need(all((taxi(p, q) >= far) == adjacent_G(p, q) for p, q in product(P, repeat=2)), f"d={d}: graph")
    return "2d+3 copies: distances and the graph G_d, d = 2,...,6"


def reduction_4(e=0):
    """all lengths times 2d-1, and 2 * ratio * (2d-1) = 2(2d-3)"""
    for d in range(3, 7):
        V, far = [(p, j) for p in corners(d) for j in range(d)], 2 * (2 * d - 3)
        point = {v: tuple((1 if i == v[1] else 2) * s for i, s in enumerate(v[0])) for v in V}
        need(all(taxi(v, x) >= far + e for v in vertices(d, 2 * d - 1) for x in point.values()), f"d={d}: vertex and point")
        need(all((taxi(point[v], point[w]) >= far) == adjacent_H(v, w) for v, w in combinations(V, 2)), f"d={d}: graph")
    return "2d+4 copies: distances and the graph H_d, d = 3,...,6"


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for a in range(total + 1):
        for rest in compositions(total - a, parts - 1):
            yield (a,) + rest


def upper(e=0):
    """lengths times 2N with N = d or 2d-1; whole points of the facet with positive signs"""
    count = 0
    for d in range(3, 7):
        N = d
        centres, r = [c for c in vertices(d, 2)], 2 * (d - 1) - e
        need(all(taxi(c, (0,) * d) <= r for c in centres), f"d={d}: origin, 2d copies")
        for x in compositions(2 * N, d):
            need(any(taxi(x, c) <= r for c in centres), f"d={d}: {x} not covered by 2d copies")
            count += 1
        N = 2 * d - 1
        centres = vertices(d, 4) + [(a, b) + (0,) * (d - 2) for a in (3, -3) for b in (3, -3)]
        r = 2 * (2 * d - 3) - e
        need(len(centres) == 2 * d + 4 and all(taxi(c, (0,) * d) <= r for c in centres), f"d={d}: origin, 2d+4 copies")
        left = [tuple(2 if i == j else 4 for j in range(d)) for i in range(d)]      # corners of the part that the first 2d copies leave
        need(any(all(taxi(x, c) <= r for x in left) for c in centres[2 * d:]), f"d={d}: one extra copy contains all of them")
        for x in compositions(2 * N, d):
            need(any(taxi(x, c) <= r for c in centres), f"d={d}: {x} not covered by 2d+4 copies")
            count += 1
    return f"upper bounds: {count} points of a facet, d = 3,...,6"


# ---------------------------------------------------------------- the proof (Sections 3 and 4)
def inside(b, x, y):
    return min(x, y) < b < max(x, y)


def red(A, B):
    return not ({1, 3} <= set(A) and {2, 4} <= set(B))


def blue(A, B):
    return red(B, A)


SIDES = ((0, 1), (0, 2), (1, 3), (2, 3))          # corners 0,1,2,3 = (-,-), (+,-), (-,+), (+,+)


def s(f, g):
    return sum(inside(g[p], f[p], f[q]) for p, q in SIDES) % 2


def u2(f, g):
    return None if not (red(f, g) or blue(f, g)) else 0 if red(f, g) else s(f, g)


def edge_rule(e=0):
    n = 0
    for f, f2, g, g2 in product(COLOURS, repeat=4):
        if not {f, f2} & {g, g2}:
            need((inside(g, f, f2) + inside(f2, g, g2) + (f < g) + (f2 < g2) + e) % 2 == 0, (f, f2, g, g2))
            n += 1
    return f"Lemma 2: {n} edges"


def crossing(e=0):
    for a, b, x, y in product(COLOURS, repeat=4):
        if not {a, b} & {x, y}:
            odd = ((a < x) + (b < x) + (a < y) + (b < y) + e) % 2 == 1
            need(odd == ({frozenset((a, b)), frozenset((x, y))} == {frozenset((1, 3)), frozenset((2, 4))}), (a, b, x, y))
    return "formula (4): four colours that cross"


def squares(e=0):
    """all eight corner values; the planted error forgets f at (-,-) and g at (+,+)"""
    n = both = 0
    for f in product(COLOURS, repeat=4):
        for g in product(*([c for c in COLOURS if all(c != f[p] for p in range(4) if p != 3 - q)] for q in range(4))):
            n += 1
            f0, f1, f2, f3, g0, g1, g2, g3 = f + g
            need(s(f, g) == ((f1 < g0) + (f2 < g0) + (f2 < g2) + (f3 < g2) + (f3 < g1) + (f1 < g1)) % 2, "hexagon")
            A, B = (f[1:], g[:3]) if e else (f, g)
            if red(A, B) and blue(A, B):
                both += 1
                need(s(f, g) == 0, (f, g))
    need((n, both) == (2652, 1948), "number of squares")
    return f"Lemma 3: {n} squares, {both} of them red and blue"


LABELS = [tuple(c for c in range(3) if m >> c & 1) for m in range(8)]
CUBE = list(product((0, 1), repeat=3))


def close(p, l, q, m, use_labels=True):
    """relation (N) on a 3-face: free places 0, 1, 2 and any other label"""
    D = [i for i in range(3) if p[i] != q[i]]
    return len(D) <= 1 or use_labels and len(D) == 2 and set(D) == {l, m}


def weights(e=0):
    """Lemma 4: the largest number of times that one colour can occur, if it occurs as an f-value and as a g-value"""
    most = most2 = 0
    for k in range(1, 9):
        for P in combinations(CUBE, k):
            Q = [q for q in CUBE if all(sum(a != b for a, b in zip(p, q)) >= 2 for p in P)]
            if not Q:
                continue
            for L in product(LABELS[1:], repeat=k):
                M = [sum(not any(close(p, l, q, m, not e) for p, ls in zip(P, L) for l in ls) for m in range(3)) for q in Q]
                if any(M):
                    w = sum(map(len, L)) + sum(M)
                    most = max(most, w)
                    if k >= 2 and sum(x > 0 for x in M) >= 2:
                        most2 = max(most2, w)
    need((most, most2) == (11, 8), (most, most2))
    return f"Lemma 4: a colour on both sides occurs at most {most} times (at most {most2} if both sides have two corners)"


def prisms(e=0):
    """the prism over a square R with the labels l and i, all colourings; the planted error leaves out one side of the prism"""
    memo, n, undefined = {}, 0, 0

    def u(f, g):
        if (f, g) not in memo:
            memo[f, g] = u2(f, g)
        return memo[f, g]
    pairs = list(product(COLOURS, repeat=2))
    for F in product(pairs, repeat=4):
        free = [[c for c in COLOURS if all(c not in F[p] for p in range(4) if p != 3 - q)] for q in range(4)]
        for G in product(*(list(product(a, repeat=2)) for a in free)):
            n += 1
            (f, f2), (g, g2) = zip(*F), zip(*G)
            total = [u(f, g), u(f2, g2)]
            if None in total:
                undefined += 1
                need(set(f) == set(g) == set(COLOURS) and f == f2 and g == g2, "colours of an undefined prism")
                continue
            total += [u((f[p], f[q], f2[p], f2[q]), (g[p], g[q], g2[p], g2[q])) for p, q in SIDES[e:]]
            need(None not in total and sum(total) % 2 == 0, (F, G))
    return f"Lemma 5, prism over a square: {n} colourings, {undefined} of them without a value of u_2"


def random_colouring(rng):
    """a colouring f, g of a 3-face with the labels 0, 1, 2 (free) and 3 (not free) that satisfies (N)"""
    X = [(side, p, l) for side in (0, 1) for p in CUBE for l in range(4)]
    near = {v: [(1 - v[0], q, m) for q in CUBE for m in range(4) if close(v[1], v[2], q, m)] for v in X}
    while True:
        left, colour = {v: set(COLOURS) for v in X}, {}
        while len(colour) < len(X):
            least = min(len(left[v]) for v in X if v not in colour)
            if not least:
                break
            v = rng.choice([v for v in X if v not in colour and len(left[v]) == least])
            colour[v] = rng.choice(sorted(left[v]))
            for w in near[v]:
                left[w].discard(colour[v])
        else:
            return colour


def three_faces(e=0):
    """Lemmas 4 and 5 on random 3-faces; the planted error leaves out one of the six squares"""
    rng, nonzero = random.Random(5), 0
    for _ in range(1500):
        c = random_colouring(rng)
        A, B = ({c[side, p, l] for p in CUBE for l in range(3)} for side in (0, 1))
        need(red(A, B) or blue(A, B), "Lemma 4")
        for l in range(4):
            values = []
            for a in range(3):
                for v in (0, 1):
                    R = [q[:a] + (v,) + q[a:] for q in ((0, 0), (1, 0), (0, 1), (1, 1))]
                    values.append(u2(tuple(c[0, p, l] for p in R), tuple(c[1, p, l] for p in R)))
            need(None not in values and sum(values[e:]) % 2 == 0, "Lemma 5")
            nonzero += any(values)
    return f"Lemmas 4 and 5: 1500 random colourings of a 3-face, 4 labels each, {nonzero} sums with terms that are not 0"


def chain(d, k):
    """the faces [i_1,...,i_k]; a free place is written 0"""
    faces = set()
    for S in combinations(range(d), k):
        sign, face = 1, []
        for i in range(d):
            face.append(0 if i in S else sign)
            sign = -sign if i in S else sign
        faces.add(tuple(face))
    return faces


def boundary(faces):
    total = set()
    for F in faces:
        for i, x in enumerate(F):
            if x == 0:
                total ^= {F[:i] + (1,) + F[i + 1:]}
                total ^= {F[:i] + (-1,) + F[i + 1:]}
    return total


def minus(faces):
    return {tuple(-x for x in F) for F in faces}


def chains(e=0):
    for d in range(2, 10):
        for k in range(1, min(d, 3) + 1):
            lower = chain(d, k - 1)
            need(boundary(chain(d, k)) == lower ^ (set() if e else minus(lower)), (d, k))
    return "Lemma 1: boundaries of e_1, e_2, e_3 for d = 2,...,9"


def summation(e=0):
    """G_d has the 4-colouring (p_1, p_2). For it, and for its images under all permutations of the colours, the sum of s over e_2 is 1."""
    for d in range(2, 8):
        P = corners(d)
        need(all((p[0], p[1]) != (q[0], q[1]) for p, q in combinations(P, 2) if adjacent_G(p, q)), "colouring")
        for perm in permutations(COLOURS):
            c = {p: perm[(p[0] > 0) + 2 * (p[1] > 0)] for p in P}
            total = 0
            for F in chain(d, 2):
                i, j = (t for t in range(d) if F[t] == 0)
                R = []
                for a, b in ((-1, -1), (1, -1), (-1, 1), (1, 1)):
                    p = list(F)
                    p[i], p[j] = a, b
                    R.append(tuple(p))
                total += s([c[p] for p in R], [c[tuple(-x for x in p)] for p in R])
            need(total % 2 == 1 - e, (d, perm))
    return "Section 3: the sum of s over e_2 is 1 for a 4-colouring of G_d, d = 2,...,7"


# ---------------------------------------------------------------- independent of the proof: small graphs by a complete search
def clique(near):
    best = []

    def go(c, P):
        nonlocal best
        best = c if len(c) > len(best) else best
        for v in sorted(P):
            if len(c) + len(P) > len(best):
                go(c + [v], {u for u in P & near[v] if u > v})
    go([], set(range(len(near))))
    return best


def colourable(near, k):
    first = clique(near)
    if len(first) > k:
        return False
    colour, seen = [None] * len(near), [[0] * k for _ in near]

    def put(v, c, step):
        colour[v] = c if step > 0 else None
        for u in near[v]:
            seen[u][c] += step

    def go(used):
        free = [v for v in range(len(near)) if colour[v] is None]
        if not free:
            return True
        v = max(free, key=lambda v: sum(x > 0 for x in seen[v]))
        for c in range(min(k, used + 1)):
            if not seen[v][c]:
                put(v, c, 1)
                if go(max(used, c + 1)):
                    return True
                put(v, c, -1)
        return False
    for c, v in enumerate(first):
        put(v, c, 1)
    return go(len(first))


def graph(V, adjacent):
    return [{b for b, w in enumerate(V) if a != b and adjacent(v, w)} for a, v in enumerate(V)]


def small_graphs(e=0):
    for d in range(2, 6):
        G = graph(corners(d), adjacent_G)
        need(not colourable(G, 3 + e) and colourable(G, 4), f"G_{d}")
    for d in (3, 4):
        H = graph([(p, j) for p in corners(d) for j in range(d)], adjacent_H)
        need(not colourable(H, 4) and not colourable(H, 5) and colourable(H, 6), f"H_{d}")
    need(len(clique(H)) == 4, "largest clique of H_4")
    return "complete search: G_2,...,G_5 need 4 colours, H_3 and H_4 need 6; at most 4 vertices of H_4 are pairwise adjacent"


TESTS = (by_hand, reduction_3, reduction_4, upper, chains, edge_rule, crossing, squares, summation, weights, prisms, three_faces, small_graphs)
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
