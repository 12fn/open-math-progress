"""Shared functions, standard library only.  All ranks here are modulo the prime p = 2^61 - 1 at random points.

A model is (n, E, In, Out): compartments 0..n-1, an edge (j, i) is a flow j -> i with rate A[i][j].
A leak set L is a set of compartments.  Column v of A sums to zero when v has no leak.
"""
import random
from itertools import combinations, permutations

p = (1 << 61) - 1
rnd = random.Random(0)


class Echelon:
    """Row space of vectors modulo p.  add(v) returns True if v is new."""

    def __init__(self, rows=()):
        self.rows = []                      # pairs (pivot, row with 1 at the pivot), in order of insertion
        for r in rows:
            self.add(r)

    def copy(self):
        e = Echelon()
        e.rows = self.rows[:]
        return e

    def add(self, v):
        v = [x % p for x in v]
        for c, r in self.rows:
            if v[c]:
                f = v[c]
                v = [(x - f * y) % p for x, y in zip(v, r)]
        c = next((k for k, x in enumerate(v) if x), None)
        if c is None:
            return False
        f = pow(v[c], -1, p)
        self.rows.append((c, [x * f % p for x in v]))
        return True


def rank(rows):
    return len(Echelon(rows).rows)


def nullspace(rows, m):
    """Basis of {x of length m : r.x = 0 for all rows r}."""
    M = [r for _, r in Echelon(rows).rows]
    piv = []
    for r in range(len(M)):                 # full reduction
        c = next(k for k, x in enumerate(M[r]) if x)
        f = pow(M[r][c], -1, p)
        M[r] = [x * f % p for x in M[r]]
        for q in range(len(M)):
            if q != r and M[q][c]:
                g = M[q][c]
                M[q] = [(x - g * y) % p for x, y in zip(M[q], M[r])]
        piv.append(c)
    out = []
    for c in range(m):
        if c not in piv:
            x = [0] * m
            x[c] = 1
            for r, k in enumerate(piv):
                x[k] = -M[r][c] % p
            out.append(x)
    return out


def reach(E, start, back=False):
    """Vertices reached from start; with back=True, vertices that reach start."""
    S = set(start)
    todo = list(S)
    while todo:
        v = todo.pop()
        for j, i in E:
            if back:
                j, i = i, j
            if j == v and i not in S:
                S.add(i)
                todo.append(i)
    return S


def sinks(n, E):
    """Strong components that no edge leaves."""
    D = [reach(E, [v]) for v in range(n)]
    return {frozenset(D[v]) for v in range(n) if all(v in D[w] for w in D[v])}


def linkage(n, E, T, L):
    """nu(L): the largest number of directed paths from T to L, no two sharing a vertex."""
    succ = [[] for _ in range(n)]
    for j, i in E:
        succ[j].append(i)
    nxt, prv = {}, {}                       # current paths; nxt[v] is None at an end in L
    count = 0
    for t in T:                             # one augmenting search from every vertex of T
        # states (v, 'in') = arrived at v from outside, (v, 'out') = may leave v
        if t in nxt and t not in prv:
            continue
        seen = {(t, 'in'): None}
        todo = [(t, 'in')]
        end = None
        while todo:
            v, side = s = todo.pop()
            new = []
            if side == 'in':
                if v in nxt:                # on a path: only backwards along it
                    if prv.get(v) is not None:
                        new = [(prv[v], 'out')]
                else:
                    new = [(v, 'out')]
            else:
                if v in L and nxt.get(v, 0) is not None:
                    end = s
                    break
                new = [(w, 'in') for w in succ[v] if nxt.get(v, -1) != w]
                if v in nxt and prv.get(v) is not None:
                    new.append((prv[v], 'out'))
            for x in new:
                if x not in seen:
                    seen[x] = s
                    todo.append(x)
        if end is None:
            continue
        chain = []
        s = end
        while s is not None:
            chain.append(s)
            s = seen[s]
        chain.reverse()
        arcs = {(v, w) for v, w in nxt.items()}
        arcs.add((end[0], None))
        for (v, a), (w, b) in zip(chain, chain[1:]):
            if b == 'in' and a == 'out':
                arcs.add((v, w))
            elif v != w:                    # step back along the path w -> v
                arcs.discard((w, v))
        nxt = dict(arcs)
        prv = {w: v for v, w in arcs if w is not None}
        count += 1
    return count


def linkage_slow(n, E, T, L):
    """The same number from the definition: search over all families of disjoint paths."""
    T = sorted(T)

    def go(k, used):
        if k == len(T):
            return 0
        best = go(k + 1, used)

        def walk(v, used):
            nonlocal best
            used = used | {v}
            if v in L:
                best = max(best, 1 + go(k + 1, used))
            for j, i in E:
                if j == v and i not in used:
                    walk(i, used)
        if T[k] not in used:
            walk(T[k], used)
        return best
    return go(0, frozenset())


def generic(n, E):
    """A random matrix of the model with leaks everywhere."""
    A = [[0] * n for _ in range(n)]
    for j, i in E:
        A[i][j] = rnd.randrange(1, p)
    for v in range(n):
        A[v][v] = rnd.randrange(p)
    return A


def point(n, E, L):
    """A random matrix in which every column outside L sums to zero."""
    A = generic(n, E)
    for v in range(n):
        if v not in L:
            A[v][v] = -sum(A[i][v] for i in range(n) if i != v) % p
    return A


def mul(X, Y):
    Z = list(zip(*Y))
    return [[sum(a * b for a, b in zip(r, c)) % p for c in Z] for r in X]


def differentials(n, E, In, Out, A):
    """Rows spanning the row space R_A of dc, in the coordinates E followed by the diagonal.

    For an output o with ancestor set H the coefficients of det(s - A_H) and of the minors are, by an invertible
    polynomial change of coordinates, the traces of A_H^k (k = 1..|H|) and the entries (o, i) of A_H^k (k < |H|).
    """
    places = [(i, j) for j, i in E] + [(v, v) for v in range(n)]
    rows = []
    for o in Out:
        H = sorted(reach(E, [o], back=True))
        m = len(H)
        ix = {v: k for k, v in enumerate(H)}
        B = [[A[i][j] for j in H] for i in H]
        pw = [[[int(i == j) for j in range(m)] for i in range(m)]]
        for _ in range(m):
            pw.append(mul(pw[-1], B))
        inside = [(ix[i], ix[j]) if i in ix and j in ix else None for i, j in places]
        for k in range(1, m + 1):
            rows.append([k * pw[k - 1][q[1]][q[0]] % p if q else 0 for q in inside])
        for i in In:
            if i in ix:
                for k in range(1, m):
                    rows.append([sum(pw[a][ix[o]][q[0]] * pw[k - 1 - a][q[1]][ix[i]] for a in range(k)) % p if q else 0
                                 for q in inside])
    return rows


def rank_on(n, E, rows, L):
    """Rank of dc restricted to the matrices whose columns outside L sum to zero."""
    m = len(E)
    return rank([[r[k] - r[m + j] for k, (j, i) in enumerate(E)] + [r[m + v] for v in sorted(L)] for r in rows])


def dimension(n, E, In, Out, L):
    """d(L), from the definition."""
    return rank_on(n, E, differentials(n, E, In, Out, point(n, E, L)), L)


def test_vector(n, A, free):
    """A random row vector d with (dA)_v = 0 for all v in free."""
    basis = nullspace([[A[i][v] for i in range(n)] for v in free], n)
    c = [rnd.randrange(1, p) for _ in basis]
    return [sum(x * b[i] for x, b in zip(c, basis)) % p for i in range(n)]


def rank_gain(n, E, R, d, free):
    """Rank of delta -> ((d delta)_v), v in free, on K_A.  R is the row space of dc at A as an Echelon.
    It equals the number of covectors (d_i at place (i, v))_i, v in free, that are new modulo R."""
    e = R.copy()
    m = len(E)
    g = 0
    for v in free:
        g += e.add([d[i] if j == v else 0 for j, i in E] + [d[v] if w == v else 0 for w in range(n)])
    return g


def star(E, Out, missed):
    """Condition (*) of Theorem 4 for the missed sinks.  Sorting by size is best (earliest deadline first)."""
    info = []
    for C in missed:
        if len({i for j, i in E if i in C and j not in C}) <= 1:
            continue
        o = [v for v in C if v in Out]
        delta = len(C) - 1 - sum(1 for j, i in E if j == o[0]) if len(o) == 1 else None
        info.append((len(C), delta))
    if len(info) <= 1:
        return True
    for k in range(len(info)):
        rest = sorted(info[:k] + info[k + 1:], key=lambda t: t[0])
        if any(d is None for _, d in rest):
            continue
        s, ok = 0, True
        for size, d in rest:
            s += d
            ok = ok and s <= size - 1
        if ok and s <= info[k][0] - 1:
            return True
    return False


def subsets(n, smallest=0):
    return [frozenset(c) for r in range(smallest, n + 1) for c in combinations(range(n), r)]


def all_models(n):
    """All models with n compartments, one from each class under relabelling."""
    P = [(j, i) for j in range(n) for i in range(n) if i != j]
    perms = list(permutations(range(n)))
    for m in range(1 << len(P)):
        E = [e for k, e in enumerate(P) if m >> k & 1]
        for In in subsets(n, 1):
            for Out in subsets(n, 1):
                key = [(sorted((q[j], q[i]) for j, i in E), sorted(q[i] for i in In), sorted(q[o] for o in Out)) for q in perms]
                if key[0] == min(key):
                    yield n, E, sorted(In), sorted(Out)
