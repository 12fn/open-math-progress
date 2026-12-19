"""PG(2,q) via homogeneous coordinates, enumerating kernels (own code)."""
from plane import GF
def build(q):
    F = GF(q); M, A, inv, neg = F.mul, F.add, F.inv, F.neg
    def norm(v):
        for c in v:
            if c:
                ic = inv[c]; return tuple(M[ic][t] for t in v)
    reps = [(x, y, 1) for x in range(q) for y in range(q)] + [(1, m, 0) for m in range(q)] + [(0, 1, 0)]
    idx = {norm(r): i for i, r in enumerate(reps)}
    assert len(idx) == len(reps)
    n = len(reps)
    L2P = []
    for cov in reps:  # lines = same normalised triples (duality)
        # solve a X + b Y + c Z = 0
        k = next(i for i in range(3) if cov[i])
        o = [i for i in range(3) if i != k]
        sols = []
        for (u, v) in [(1, t) for t in range(q)] + [(0, 1)]:
            vec = [0, 0, 0]; vec[o[0]] = u; vec[o[1]] = v
            s = A[M[cov[o[0]]][u]][M[cov[o[1]]][v]]
            vec[k] = M[neg[s]][inv[cov[k]]]
            sols.append(idx[norm(vec)])
        assert len(set(sols)) == q + 1
        L2P.append(sols)
    P2L = [[] for _ in range(n)]
    for j, s in enumerate(L2P):
        for i in s: P2L[i].append(j)
    assert all(len(s) == q + 1 for s in P2L)
    return P2L, L2P
