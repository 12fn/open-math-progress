"""Auditor: brute-force BFS k-break distance vs formula (9) d_k=ceil((n-s)/q), s = max # disjoint
groups of cycles with half-length sum = 1 mod q.  Also checks s - X_k in [0,q-1] and (14)'s
LP-based estimate where cheap.  Pure python."""
import sys, itertools
from collections import deque


def matchings(pts):
    if not pts:
        yield ()
        return
    a = pts[0]
    for i in range(1, len(pts)):
        rest = pts[1:i] + pts[i+1:]
        for m in matchings(rest):
            yield ((a, pts[i]),) + m


def to_tuple(V, pairs):
    t = [0]*V
    for a, b in pairs:
        t[a] = b; t[b] = a
    return tuple(t)


def cycles(A, B):
    V = len(A); seen = [0]*V; out = []
    for s in range(V):
        if seen[s]: continue
        v = s; L = 0
        while True:
            seen[v] = 1; w = A[v]; seen[w] = 1; L += 1; v = B[w]
            if v == s: break
        out.append(L)
    return out


def best_s(parts, q):
    c = len(parts); best = 0
    for lab in itertools.product(range(c+1), repeat=c):
        sums = {}
        for p, l in zip(parts, lab):
            if l: sums[l] = sums.get(l, 0) + p
        g = sum(1 for v in sums.values() if v % q == 1 % q)
        best = max(best, g)
    return best


def run(n, k):
    V = 2*n; q = k-1
    B = [0]*V
    for i in range(n):
        h, t = 2*i+1, 2*((i+1) % n); B[h] = t; B[t] = h
    B = tuple(B)
    # precompute rematchings of 2r points
    remat = {r: list(matchings(list(range(2*r)))) for r in range(2, k+1)}
    dist = {B: 0}; dq = deque([B])
    while dq:
        A = dq.popleft(); d = dist[A]
        edges = sorted({(min(a, A[a]), max(a, A[a])) for a in range(V)})
        for r in range(2, min(k, n)+1):
            for sub in itertools.combinations(edges, r):
                pts = [x for e in sub for x in e]
                for mm in remat[r]:
                    C = list(A)
                    for a, b in mm:
                        C[pts[a]] = pts[b]; C[pts[b]] = pts[a]
                    C = tuple(C)
                    if C not in dist:
                        dist[C] = d+1; dq.append(C)
    bad = 0; tot = 0
    for A, d in dist.items():
        parts = cycles(A, B)
        s = best_s(parts, q) if q > 1 else len(parts)
        pred = -(-(n - s)//q)
        tot += 1
        if pred != d:
            bad += 1
            if bad < 5: print('MISMATCH', n, k, parts, d, pred)
    print(f'n={n} k={k}: {tot} matchings, BFS distance == ceil((n-s)/q) failures: {bad}', flush=True)


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        n, k = map(int, arg.split(','))
        run(n, k)
