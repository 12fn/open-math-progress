"""Independent catafusene builder and exact index. Imports nothing from the author's folder.
A system is nb[cell] = {edge: (cell', edge')}; fused edges on one cell are never adjacent.
Matching probabilities come from the inverse of a biadjacency matrix (bipartite plane graph,
all bounded faces hexagons, so |det| counts perfect matchings), not from ladder ratios."""
from fractions import Fraction as F

def legal(cell):
    return [e for e in range(6) if not any((e+d) % 6 in cell for d in (-1, 0, 1))]

def add(nb, c, e):
    r = [dict(x) for x in nb]
    r.append({0: (c, e)}); r[c][e] = (len(nb), 0)
    return r

def code(nb):
    """canonical string: rooted at every leaf cell, both reflections"""
    if len(nb) == 1: return '.'
    def rec(c, e, s):
        out = '('
        for d in (2, 3, 4):
            f = (e+s*d) % 6
            out += rec(*nb[c][f], s) if f in nb[c] else '.'
        return out+')'
    best = None
    for c, x in enumerate(nb):
        if len(x) == 1:
            (e, (c2, e2)), = x.items()
            for s in (1, -1):
                # a fused edge is seen with opposite orientation from the two sides, s is kept
                t = rec(c2, e2, s)
                if best is None or t < best: best = t
    return best

def all_systems(hmax):
    level = {'.': [{}]}
    yield 1, level
    for h in range(2, hmax+1):
        new = {}
        for nb in level.values():
            for c in range(len(nb)):
                for e in legal(nb[c]):
                    t = add(nb, c, e); k = code(t)
                    if k not in new: new[k] = t
        level = new
        yield h, level

def star_system(a, b, c):
    nb = [{}]
    for port, l in ((0, a), (2, b), (4, c)):
        cur, e = 0, port
        for _ in range(l):
            nb = add(nb, cur, e); cur, e = len(nb)-1, 3
    return nb

def faces(nb):
    """vertex lists; edge e joins corner e and e+1. Glue reverses orientation."""
    V = [None]*len(nb); V[0] = list(range(6)); n = 6; st = [0]
    while st:
        c = st.pop()
        for e, (d, f) in nb[c].items():
            if V[d] is None:
                r = [None]*6
                r[f], r[(f+1) % 6] = V[c][(e+1) % 6], V[c][e]
                for i in range(6):
                    if r[i] is None: r[i] = n; n += 1
                V[d] = r; st.append(d)
    assert n == 4*len(nb)+2
    return V

def edges(V):
    E = sorted({tuple(sorted((r[i], r[(i+1) % 6]))) for r in V for i in range(6)})
    assert len(E) == 5*len(V)+1
    return E

def int_inverse(A):
    """fraction-free Gauss-Jordan: returns det, adjugate-like D with A*D = det*I"""
    n = len(A); M = [list(r)+[int(i == j) for j in range(n)] for i, r in enumerate(A)]
    prev = 1
    for k in range(n):
        p = next(i for i in range(k, n) if M[i][k])
        if p != k: M[k], M[p] = M[p], [-x for x in M[k]]
        q = M[k][k]; R = M[k]
        for i in range(n):
            if i != k:
                f = M[i][k]
                M[i] = [(q*x-f*y)//prev for x, y in zip(M[i], R)]
        prev = q
    return prev, [r[n:] for r in M]

def fl_inverse(A):
    n = len(A); M = [list(map(float, r))+[float(i == j) for j in range(n)] for i, r in enumerate(A)]
    for k in range(n):
        p = max(range(k, n), key=lambda i: abs(M[i][k])); M[k], M[p] = M[p], M[k]
        q = M[k][k]; M[k] = R = [x/q for x in M[k]]
        for i in range(n):
            f = M[i][k]
            if i != k and f: M[i] = [x-f*y for x, y in zip(M[i], R)]
    return [r[n:] for r in M]

def matching_multiplicities(n, E):
    adj = [[] for _ in range(n)]
    for u, v in E: adj[u].append(v); adj[v].append(u)
    col = {0: 0}; st = [0]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in col: col[v] = 1-col[u]; st.append(v)
            assert col[v] != col[u]
    A = [v for v in range(n) if col[v] == 0]; B = [v for v in range(n) if col[v]]
    ia = {v: i for i, v in enumerate(A)}; ib = {v: i for i, v in enumerate(B)}
    m = [[0]*len(B) for _ in A]
    for u, v in E:
        if col[u]: u, v = v, u
        m[ia[u]][ib[v]] = 1
    d, adjm = int_inverse(m)
    w = {}
    for u, v in E:
        a, b = (v, u) if col[u] else (u, v)
        w[u, v] = abs(adjm[ib[b]][ia[a]])
    M = abs(d)
    s = [0]*n
    for (u, v), x in w.items(): s[u] += x; s[v] += x
    assert all(x == M for x in s) and min(w.values()) > 0
    return M, w

def brute(n, E):
    adj = [set() for _ in range(n)]
    for u, v in E: adj[u].add(v); adj[v].add(u)
    cnt = {e: 0 for e in E}; tot = 0
    def go(free, pick):
        nonlocal tot
        if not free:
            tot += 1
            for e in pick: cnt[e] += 1
            return
        u = min(free)
        for v in adj[u] & free: go(free-{u, v}, pick+[(min(u, v), max(u, v))])
    go(frozenset(range(n)), [])
    return tot, cnt

def index(nb, exact=True):
    n = 4*len(nb)+2; E = edges(faces(nb)); M, w = matching_multiplicities(n, E)
    L = [[0]*(n-1) for _ in range(n-1)]
    for (u, v), x in w.items():
        for a, b in ((u, v), (v, u)):
            if a < n-1:
                L[a][a] += x
                if b < n-1: L[a][b] -= x
    if exact:
        d, Z = int_inverse(L)
        return M, F(M*(n*sum(Z[i][i] for i in range(n-1))-sum(map(sum, Z))), d)
    Z = fl_inverse(L)
    return M, M*(n*sum(Z[i][i] for i in range(n-1))-sum(map(sum, Z)))

def balanced(h):
    H = h-1
    return (H//3, (H+1)//3, (H+2)//3)
