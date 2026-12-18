"""The min-plus recursion Phi: lower bounds for set-to-set distances with m sizes
from those with m-1 sizes, by decomposing a path at the moves of the largest size.

Types (depth 1):  I, G, F_k (k=0,1,2), T_{k,a} (a in TOWER[k]).
  I_m   = {(A0,...,A0)}            G_m = {(AG,...,AG)}
  F_k,m = TOWER[k]^m               T_{k,a},m = {top = a} x TOWER[k]^(m-1)
Decomposition of a type at the top level:  type -> (set of top arrangements, lower type)
  I -> ({A0}, I)   G -> ({AG}, G)   F_k -> (TOWER[k], F_k)   T_{k,a} -> ({a}, F_k)
"""
import heapq, sys
from model import *

def load(path):
    with open(path) as f:
        n, nT = map(int, f.readline().split())
        names = []; M = []
        for line in f:
            p = line.split(); names.append(p[0]); M.append(list(map(int, p[1:])))
    return n, names, M

def read_types(path):
    T = []
    for line in open(path):
        p = line.split(); d = int(p[1]); T.append((p[0], list(map(int, p[2:2+d])), int(p[2+d])))
    return T

def top_decomp(t, T):
    """(list of top arrangements, name of lower type) for type t=(name, prefix, tail)"""
    name, pre, tail = t
    tailname = ["I", "G", "F0", "F1", "F2"][tail]
    if pre:
        if len(pre) == 1: return [pre[0]], tailname
        # depth >= 2: lower type has prefix pre[1:]
        for (nm, p2, t2) in T:
            if p2 == pre[1:] and t2 == tail: return [pre[0]], nm
        raise KeyError
    if tail == 0: return [A0], "I"
    if tail == 1: return [AG], "G"
    return TOWER[tail-2], tailname

def tower_types(T):
    """the finest tower types: partition of F_k (those with maximal prefix length)"""
    d = max(len(p) for _, p, _ in T)
    return [(nm, p, tail) for (nm, p, tail) in T if len(p) == d and tail >= 2] if d > 0 else [t for t in T if t[2] >= 2]

def phi(T, F, edges_only=False):
    """F: dict (name,name)->cost for m-1 sizes (may be any numeric type supporting +, <).
    returns dict for m sizes.  Graph for source type s:
      nodes ('S',a) for a in top(s); (a,tau) for a in ARR, tau finest tower type; ('E',t,a).
    """
    fin = tower_types(T)
    rod = {nm: tail-2 for nm, p, tail in fin}
    out = {}
    for s in T:
        tops_s, low_s = top_decomp(s, T)
        # Dijkstra from all (a, low_s) a in tops_s
        dist = {}; pq = []; cnt = 0
        for a in tops_s:
            heapq.heappush(pq, (0, cnt, ('S', a))); cnt += 1
        while pq:
            d, _, v = heapq.heappop(pq)
            if v in dist: continue
            dist[v] = d
            if v[0] == 'S':
                a = v[1]
                for (nm, p, tail) in fin:
                    w = (a, nm)
                    if w not in dist: heapq.heappush(pq, (d + F[(low_s, nm)], cnt, w)); cnt += 1
            else:
                a, nm = v; k = rod[nm]
                for pi, (i, j) in enumerate(PAIRS):
                    if i == k or j == k: continue
                    b = MV[a][pi]
                    if b >= 0 and (b, nm) not in dist:
                        heapq.heappush(pq, (d + 1, cnt, (b, nm))); cnt += 1
                for (nm2, p, tail) in fin:
                    if nm2 != nm and (a, nm2) not in dist:
                        heapq.heappush(pq, (d + F[(nm, nm2)], cnt, (a, nm2))); cnt += 1
        for t in T:
            tops_t, low_t = top_decomp(t, T)
            best = None
            for a in tops_t:
                if a in tops_s:
                    c = F[(low_s, low_t)]
                    if best is None or c < best: best = c
                for (nm, p, tail) in fin:
                    c = dist[(a, nm)] + F[(nm, low_t)]
                    if best is None or c < best: best = c
            out[(s[0], t[0])] = best
    return out

if __name__ == "__main__":
    T = read_types(sys.argv[1])
    pat = sys.argv[2]; lo, hi = int(sys.argv[3]), int(sys.argv[4])
    Fs = {}
    for n in range(lo, hi + 1):
        _, names, M = load(pat % n)
        Fs[n] = {(names[i], names[j]): M[i][j] for i in range(len(names)) for j in range(len(names))}
    for n in range(lo + 1, hi + 1):
        P = phi(T, Fs[n-1])
        bad = [(k, P[k], Fs[n][k]) for k in P if P[k] != Fs[n][k]]
        print("m=%d: Phi(F_%d) vs F_%d: %d of %d entries differ; Phi>F in %d (must be 0)" % (
            n, n-1, n, len(bad), len(P), sum(1 for b in bad if b[1] > b[2])))
        print("   I->G: Phi", P[("I", "G")], "true", Fs[n][("I", "G")])
        for b in bad[:8]: print("   ", b)
