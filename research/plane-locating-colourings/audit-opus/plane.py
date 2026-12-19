"""Independent (audit-opus) field / PG(2,q) / colouring checker. No imports from the audited code."""
from collections import deque

def factor_pp(q):
    for p in range(2, q + 1):
        if q % p == 0:
            d, r = 0, q
            while r % p == 0:
                r //= p; d += 1
            return (p, d) if r == 1 else None
    return None

class GF:
    """GF(p^d) as F_p[X]/(X^d + f(X)); element e <-> base-p digits, constant first."""
    def __init__(self, q, f=None):
        pd = factor_pp(q); assert pd, q
        self.p, self.d = pd; self.q = q
        p, d = pd
        if f is None:
            f = self._find_irred()
        self.f = f
        self.mul = [[self._mul(a, b) for b in range(q)] for a in range(q)]
        self.add = [[self._add(a, b) for b in range(q)] for a in range(q)]
        self.neg = [next(b for b in range(q) if self.add[a][b] == 0) for a in range(q)]
        # field check: every nonzero has an inverse (finite comm. ring => field)
        self.inv = [None] * q
        for a in range(1, q):
            invs = [b for b in range(q) if self.mul[a][b] == 1]
            if len(invs) != 1:
                raise ValueError("not a field: q=%d f=%d" % (q, f))
            self.inv[a] = invs[0]
    def digits(self, e):
        out = []
        for _ in range(self.d):
            out.append(e % self.p); e //= self.p
        return out
    def undig(self, ds):
        e = 0
        for c in reversed(ds): e = e * self.p + c
        return e
    def _add(self, a, b):
        return self.undig([(x + y) % self.p for x, y in zip(self.digits(a), self.digits(b))])
    def _mul(self, a, b):
        p, d = self.p, self.d
        A, B = self.digits(a), self.digits(b)
        prod = [0] * (2 * d)
        for i in range(d):
            for j in range(d):
                prod[i + j] = (prod[i + j] + A[i] * B[j]) % p
        fd = self.digits(self.f)  # X^d = -f(X)
        for k in range(2 * d - 1, d - 1, -1):
            c = prod[k]
            if c:
                prod[k] = 0
                for i in range(d):
                    prod[k - d + i] = (prod[k - d + i] - c * fd[i]) % p
        return self.undig(prod[:d])
    def _find_irred(self):
        for f in range(self.p ** self.d):
            try:
                self.f = f
                q = self.q
                ok = True
                for a in range(1, q):
                    if not any(self._mul(a, b) == 1 for b in range(1, q)):
                        ok = False; break
                if ok: return f
            except Exception:
                pass
        raise ValueError

def build_plane(F):
    """Points and lines in the audited certificate indexing, incidence from homogeneous coords."""
    q = F.q; M, A = F.mul, F.add
    pts = [(x, y, 1) for x in range(q) for y in range(q)] + [(1, m, 0) for m in range(q)] + [(0, 1, 0)]
    m1 = F.neg[1]
    lns = [(m, m1, b) for m in range(q) for b in range(q)] + [(1, 0, F.neg[c]) for c in range(q)] + [(0, 0, 1)]
    n = q * q + q + 1
    assert len(set(pts)) == n and len(set(lns)) == n
    # sanity: normalised representatives pairwise non-proportional
    def norm(v):
        for c in v:
            if c:
                ic = F.inv[c]; return tuple(M[ic][t] for t in v)
    assert len(set(map(norm, pts))) == n and len(set(map(norm, lns))) == n
    P2L = [[] for _ in range(n)]; L2P = [[] for _ in range(n)]
    for j, (a, b, c) in enumerate(lns):
        for i, (X, Y, Z) in enumerate(pts):
            if A[A[M[a][X]][M[b][Y]]][M[c][Z]] == 0:
                P2L[i].append(j); L2P[j].append(i)
    assert all(len(s) == q + 1 for s in P2L) and all(len(s) == q + 1 for s in L2P)
    return P2L, L2P

def plane_axioms(P2L, L2P):
    """two points -> exactly one common line; two lines -> exactly one common point"""
    n = len(P2L)
    for side in (P2L, L2P):
        sets = [set(s) for s in side]
        # count pairs covered: sum over 'other' vertices of C(q+1,2) must equal C(n,2) and no pair twice
        other = L2P if side is P2L else P2L
        seen = set()
        for nb in other:
            for i in range(len(nb)):
                for j in range(i + 1, len(nb)):
                    key = (nb[i], nb[j])
                    if key in seen: return False
                    seen.add(key)
        if len(seen) != n * (n - 1) // 2: return False
    return True

def graph(P2L, L2P):
    n = len(P2L)
    adj = [list(n + j for j in P2L[i]) for i in range(n)] + [list(L2P[j]) for j in range(n)]
    return adj

def is_proper(adj, col):
    return all(col[u] != col[v] for u in range(len(adj)) for v in adj[u])

def is_NL(adj, col):
    if not is_proper(adj, col): return False, "improper"
    seen = {}
    for v in range(len(adj)):
        key = (col[v], frozenset(col[w] for w in adj[v]))
        if key in seen: return False, ("NL clash", seen[key], v)
        seen[key] = v
    return True, None

def is_locating(adj, col):
    if not is_proper(adj, col): return False, "improper"
    N = len(adj); cols = sorted(set(col))
    dist = []
    for c in cols:
        d = [-1] * N; dq = deque()
        for v in range(N):
            if col[v] == c: d[v] = 0; dq.append(v)
        while dq:
            v = dq.popleft()
            for w in adj[v]:
                if d[w] < 0: d[w] = d[v] + 1; dq.append(w)
        dist.append(d)
    codes = set()
    for v in range(N):
        codes.add(tuple(d[v] for d in dist))
    return len(codes) == N, None
