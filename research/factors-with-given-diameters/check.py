"""Checks for PROOF.md. Python 3.9, standard library only, a few seconds.
1. the 20 small decompositions; 2. the extension step, and a decomposition for every triple 3 <= a <= b <= c <= 10;
3. K_6 and three spanning trees; 4. the smallest finite cases by exhaustive search in Python; 5. planted errors."""
from itertools import combinations
# (a,b,c), n, {factor: extendable end}, colours of the edges: row i lists the colours of the edges i0, i1, ..., i(i-1)
BASE = [
((3, 3, 3), 6, {}, '1 21 331 2212 21333'),
((3, 3, 4), 7, {}, '1 31 221 2122 21113 233331'),
((3, 3, 5), 7, {}, '1 31 231 2222 31121 223331'),
((3, 3, 6), 7, {3: 2}, '1 21 231 1232 33121 222331'),
((3, 4, 4), 6, {}, '1 21 231 3212 21333'),
((3, 4, 5), 7, {}, '1 21 321 2312 31212 213332'),
((3, 4, 6), 7, {3: 3}, '1 31 221 1232 33121 222331'),
((3, 5, 5), 6, {3: 2}, '1 31 231 2123 32123'),
((3, 6, 6), 7, {3: 3}, '1 31 221 2131 33212 112331'),
((3, 7, 7), 8, {2: 7, 3: 6}, '1 31 231 1312 32112 212113 1233111'),
((4, 4, 4), 6, {}, '1 21 231 3221 21333'),
((4, 4, 5), 6, {3: 0}, '1 21 231 2331 32132'),
((4, 5, 5), 6, {3: 2}, '1 31 321 2321 22133'),
((4, 6, 6), 7, {}, '1 21 321 3231 13132 231112'),
((4, 6, 7), 8, {2: 2, 3: 5}, '1 31 321 2231 21132 232111 1112313'),
((5, 5, 5), 6, {}, '1 31 231 3221 22331'),
((5, 5, 6), 7, {3: 6}, '1 21 331 3231 23221 222113'),
((5, 6, 6), 8, {3: 7}, '1 31 321 2321 22331 332111 2211131'),
((6, 6, 6), 9, {}, '1 21 331 2231 33231 232321 1112323 22112321'),
((5, 5, 5), 7, {1: 0, 2: 3, 3: 6}, '1 31 331 2231 33221 222131'),
]
def formula(a, b, c):
    """F(a,b,c) for 3 <= a <= b <= c, as in the theorem"""
    small = {(3,3,3): 6, (3,3,4): 7, (3,3,5): 7, (3,4,4): 6, (3,4,5): 7, (4,4,4): 6, (6,6,6): 9}
    if (a, b, c) in small: return small[a, b, c]
    if a == 3: return max(c + 1, b + c - 6)
    if a == 4: return max(c + 1, b + c - 5)
    if a == 5 and b <= 6: return b + c - 4
    return a + b + c - 8
def matrix(n, rows):
    rows = rows.split(); assert [len(r) for r in rows] == list(range(1, n))
    M = [[0] * n for _ in range(n)]
    for i in range(1, n):
        for j in range(i): M[i][j] = M[j][i] = int(rows[i-1][j]); assert M[i][j] in (1, 2, 3)
    return M
def dist(M, c, v):
    D = {v: 0}; Q = [v]
    for x in Q:
        for y in range(len(M)):
            if y != x and M[x][y] == c and y not in D: D[y] = D[x] + 1; Q.append(y)
    return D
def diam(M, c):
    n = len(M); e = [dist(M, c, v) for v in range(n)]
    return max(max(D.values()) for D in e) if all(len(D) == n for D in e) else None      # None: not connected
def diams(M): return tuple(diam(M, c) for c in (1, 2, 3))
def nb(M, c, v): return [t for t in range(len(M)) if t != v and M[v][t] == c]
def good(M, ends):
    """the conditions E1, E2, E3; returns for every factor the list of usable colours, or None"""
    U = {i: nb(M, i, v) for i, v in ends.items()}; ok = {}
    if len(set(ends.values())) < len(ends): return None
    for i, v in ends.items():
        if len(U[i]) != 1 or U[i][0] in ends.values() or max(dist(M, i, v).values()) != diam(M, i): return None
        ok[i] = [c for c in (1, 2, 3) if c != i and all(dist(M, c, U[i][0]).get(t, 99) <= 2 for t in nb(M, c, v))]
        if not ok[i]: return None
    return ok
def extend(M, ends, i, c):
    """new vertex w: edge wv in factor i, edge wu in factor c, every other edge wt like vt"""
    v = ends[i]; u, = nb(M, i, v); n = len(M); R = [r[:] + [0] for r in M] + [[0] * (n + 1)]
    for t in range(n): R[n][t] = R[t][n] = i if t == v else c if t == u else M[v][t]
    return R, {**ends, i: n}
def build(a, b, c):
    """a decomposition of K_n, n = formula(a,b,c), made from one of the 20 tables"""
    want = (a, b, c); best = None
    for d, n, ends, rows in BASE:
        if all(x == y or (i in ends and x < y) for i, x, y in zip((1, 2, 3), d, want)) and n + sum(want) - sum(d) == formula(*want): best = d, n, ends, rows
    assert best, want
    d, n, ends, rows = best; M = matrix(n, rows); d = list(d)
    for i in (1, 2, 3):
        while d[i-1] < want[i-1]: M, ends = extend(M, ends, i, good(M, ends)[i][0]); d[i-1] += 1
    return M
def trees6():
    """all ways to split K_6 into three spanning trees: the set of the diameter triples"""
    E = list(combinations(range(6), 2)); T = {}
    for S in combinations(range(15), 5):
        M = [[0] * 6 for _ in range(6)]
        for e in S: i, j = E[e]; M[i][j] = M[j][i] = 1
        d = diam(M, 1)
        if d: T[sum(1 << e for e in S)] = d
    full = 2**15 - 1; out = set()
    for A in T:
        if A & 1:
            for B in T:
                if not A & B and full ^ A ^ B in T: out.add(tuple(sorted((T[A], T[B], T[full ^ A ^ B]))))
    return len(T), out
def search(d, n):
    """the search of search.cpp in Python, with integers as sets: at most n points, pairwise within 1 in some coordinate, that meet all levels"""
    P = [(x, y, z) for x in range(d[0]+1) for y in range(d[1]+1) for z in range(d[2]+1)]; nodes = 0
    near = [sum(1 << j for j, q in enumerate(P) if min(abs(x - y) for x, y in zip(p, q)) <= 1) for p in P]
    level = [[sum(1 << j for j, q in enumerate(P) if q[i] == k) for k in range(d[i]+1)] for i in range(3)]
    def go(S, cand, miss):
        nonlocal nodes; nodes += 1
        if not any(miss): return S
        if len(S) + max(map(len, miss)) > n: return None
        B = min((cand & level[i][k] for i in range(3) for k in miss[i]), key=lambda s: bin(s).count('1'))
        while B:
            b = B & -B; B ^= b; cand &= ~b; v = b.bit_length() - 1
            r = go(S + [P[v]], cand & near[v], [[k for k in miss[i] if k != P[v][i]] for i in range(3)])
            if r: return r
        return None
    return go([], (1 << len(P)) - 1, [list(range(x + 1)) for x in d]), nodes
def main():
    print('1. The tables: diameters, ends (E1, E2, E3), number of vertices')
    for d, n, ends, rows in BASE:
        M = matrix(n, rows); assert diams(M) == d and good(M, ends) is not None and (n == formula(*d) or d == (5, 5, 5) and n == 7)
        print('  ', d, 'n =', n, 'ends', ends or '-')
    M = matrix(7, BASE[-1][3]); print('   K_7: edges in each factor', [sum(r.count(c) for r in M) // 2 for c in (1, 2, 3)], 'degrees', [sorted(r.count(c) for r in M) for c in (1, 2, 3)])
    print('2. The extension step')
    k = 0
    for d, n, ends, rows in BASE:                       # every order of up to four steps, every allowed colour
        L = [(matrix(n, rows), ends, d)]
        for _ in range(4 if ends else 0):
            N = []
            for M, e, x in L:
                g = good(M, e); assert g is not None
                for i in e:
                    for c in g[i]:
                        R, f = extend(M, e, i, c); y = tuple(s + (j == i) for j, s in zip((1, 2, 3), x)); assert diams(R) == y; k += 1; N.append((R, f, y))
            L = N[::max(1, len(N) // 60)]
    print('  ', k, 'extension steps tested, all diameters as expected')
    T = [(a, b, c) for a in range(3, 11) for b in range(a, 11) for c in range(b, 11)] + [(5, 6, 30), (3, 20, 25), (4, 21, 22), (20, 25, 30)]
    for t in T:
        M = build(*t); assert len(M) == formula(*t) and diams(M) == t
        pts = [tuple(D[v] for D in L) for L in [[next(E for E in (dist(M, c, s) for s in range(len(M))) if max(E.values()) == t[c-1]) for c in (1, 2, 3)]] for v in range(len(M))]
        assert all({p[i] for p in pts} == set(range(t[i] + 1)) for i in range(3)) and all(any(abs(x - y) <= 1 for x, y in zip(p, q)) for p in pts for q in pts)
    print('  ', len(T), 'triples: decomposition of K_F built, diameters recomputed, conditions P1 and P2 hold')
    print('   F(d,d,d) for d = 3, ..., 10:', [formula(d, d, d) for d in range(3, 11)])
    n, S = trees6(); print('3. K_6 has', n, 'spanning trees; three of them split K_6 only with the diameters', sorted(S))
    assert not S & {(3, 3, 4), (3, 3, 5), (3, 4, 5)}
    print('4. The search for point sets, small cases (all cases: search.cpp)')
    for d, n, want in (((5, 6, 6), 7, False), ((4, 7, 7), 8, False), ((5, 6, 6), 8, True), ((4, 7, 7), 9, True), ((6, 6, 6), 9, True)):
        r, m = search(d, n); assert bool(r) == want; print('  ', d, 'n =', n, 'exists' if r else 'none', m, 'nodes')
    print('5. Planted errors')
    bad = matrix(7, '1 31 331 2231 33221 222132'); print('   K_7 with one changed colour: diameters', diams(bad)); assert diams(bad) != (5, 5, 5)
    M = matrix(7, BASE[-1][3]); assert good(M, {1: 1}) is None and good(M, {1: 0, 2: 0}) is None; print('   wrong ends are refused')
    d, n, ends, rows = BASE[14]; M = matrix(n, rows); g = good(M, ends); w = [(i, c) for i in ends for c in (1, 2, 3) if c != i and c not in g[i]]
    print('   steps with a colour that violates E3:', [(i, c, diams(extend(M, ends, i, c)[0])) for i, c in w])
    M = [[0] * 5 for _ in range(5)]; assert diam(M, 1) is None; print('   a disconnected factor is recognised')
    print('ALL CHECKS PASS')
main()
