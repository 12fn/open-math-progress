"""Shared tools: chord diagrams, interlace matrices, Smith forms, Laplacians. Standard library only."""
from fractions import Fraction
from itertools import combinations


def smith(M):
    """Invariant factors > 1 of a nonsingular integer matrix, as a sorted tuple (exact)."""
    M = [list(r) for r in M]
    n, out, k = len(M), [], 0
    while k < n:
        while True:
            p = min(((abs(M[i][j]), i, j) for i in range(k, n) for j in range(k, n) if M[i][j]), default=None)
            if p is None:
                raise ValueError("singular matrix")
            _, i, j = p
            M[k], M[i] = M[i], M[k]
            for r in M:
                r[k], r[j] = r[j], r[k]
            a, clean = M[k][k], True
            for i in range(k + 1, n):
                q = M[i][k] // a
                if q:
                    M[i] = [x - q * y for x, y in zip(M[i], M[k])]
                clean &= M[i][k] == 0
            for j in range(k + 1, n):
                q = M[k][j] // a
                if q:
                    for r in M[k:]:
                        r[j] -= q * r[k]
                clean &= M[k][j] == 0
            if clean:
                bad = next((i for i in range(k + 1, n) for j in range(k + 1, n) if M[i][j] % a), None)
                if bad is None:
                    break
                M[k] = [x + y for x, y in zip(M[k], M[bad])]
        out.append(abs(M[k][k]))
        k += 1
    return tuple(x for x in out if x > 1)


def det(M):
    """Determinant of an integer matrix (Bareiss)."""
    M, n, s, prev = [list(r) for r in M], len(M), 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            i = next((i for i in range(k + 1, n) if M[i][k]), None)
            if i is None:
                return 0
            M[k], M[i], s = M[i], M[k], -s
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return s * M[-1][-1] if n else 1


def inverse(M):
    n = len(M)
    R = [[Fraction(x) for x in r] + [Fraction(i == j) for j in range(n)] for i, r in enumerate(M)]
    for k in range(n):
        i = next(i for i in range(k, n) if R[i][k])
        R[k], R[i] = R[i], R[k]
        R[k] = [x / R[k][k] for x in R[k]]
        for i in range(n):
            if i != k and R[i][k]:
                R[i] = [x - R[i][k] * y for x, y in zip(R[i], R[k])]
    return [r[n:] for r in R]


def plus_one(A):
    return [[x + (i == j) for j, x in enumerate(r)] for i, r in enumerate(A)]


def connected(A):
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for j in range(len(A)):
            if (A[i][j] or A[j][i]) and j not in seen:
                seen.add(j)
                todo.append(j)
    return len(seen) == len(A)


def interlace(word):
    """Signed interlace matrix of a chord diagram, given as a cyclic word in which every letter occurs twice."""
    pos = {}
    for i, c in enumerate(word):
        pos.setdefault(c, []).append(i)
    ends = list(pos.values())
    assert all(len(p) == 2 for p in ends)
    A = [[0] * len(ends) for _ in ends]
    for i, (a, b) in enumerate(ends):
        for j, (x, y) in enumerate(ends):
            if a < x < b < y:
                A[i][j], A[j][i] = 1, -1
    return A


def quasi_trees(word):
    """All sets T of chords such that the disc with the ribbons of T attached has one boundary curve (from the definition)."""
    n, pos = len(word), {}
    for i, c in enumerate(word):
        pos.setdefault(c, []).append(i)
    names, other = list(pos), [0] * n
    for a, b in pos.values():
        other[a], other[b] = b, a
    out = []
    for size in range(len(names) + 1):
        for T in combinations(range(len(names)), size):
            chosen = {names[i] for i in T}
            place, steps = 0, 0
            while True:                      # walk along the boundary; at an end of a chosen chord cross to its other end
                place, steps = (place + 1) % n, steps + 1
                if word[place] in chosen:
                    place = other[place]
                if place == 0:
                    break
            if steps == n:
                out.append(frozenset(T))
    return out


def reduced_laplacian(v, edges):
    L = [[0] * v for _ in range(v)]
    for a, b in edges:
        L[a][a] += 1
        L[b][b] += 1
        L[a][b] -= 1
        L[b][a] -= 1
    return [r[1:] for r in L[1:]]


def jacobian(v, edges):
    return smith(reduced_laplacian(v, edges))


def two_connected(v, edges):
    """Connected, and connected after the removal of any vertex."""
    for gone in [None] + (list(range(v)) if v > 2 else []):
        left = [x for x in range(v) if x != gone]
        seen, todo = {left[0]}, [left[0]]
        while todo:
            x = todo.pop()
            for a, b in edges:
                for p, q in ((a, b), (b, a)):
                    if p == x and q != gone and q not in seen:
                        seen.add(q)
                        todo.append(q)
        if len(seen) < len(left):
            return False
    return True


def multigraphs(v, top):
    """Labelled multigraphs without loops on v vertices with degrees top >= deg(0) >= deg(1) >= ... >= 1.
    Every multigraph without isolated vertices and with largest degree <= top is isomorphic to one of them."""
    pairs = list(combinations(range(v), 2))
    deg, mult = [0] * v, [0] * len(pairs)

    def go(i):
        if i == len(pairs):
            if deg[-1] >= 1:
                yield [p for p, m in zip(pairs, mult) for _ in range(m)]
            return
        a, b = pairs[i]
        limit = min((deg[a - 1] if a else top) - deg[a], top - deg[b])
        for m in range(limit + 1):
            deg[a] += m
            deg[b] += m
            mult[i] = m
            if b < v - 1 or (deg[a] >= 1 and (a == 0 or deg[a] <= deg[a - 1])):
                if not (b == v - 1 and a == v - 2 and deg[b] > deg[a]):
                    yield from go(i + 1)
            deg[a] -= m
            deg[b] -= m
        mult[i] = 0

    return go(0)
