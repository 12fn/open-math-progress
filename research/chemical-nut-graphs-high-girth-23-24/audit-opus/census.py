"""Independent census: read geng output (connected, mindeg>=2, maxdeg<=3, girth>=8 via prune),
re-verify each graph's properties, classify nut status with exact integer arithmetic.
Usage: census.py n files...   -> prints bins and writes nuts_n.g6"""
import sys, collections
import networkx as nx
from pynauty import Graph, certificate

def bareiss_det(M):
    M = [row[:] for row in M]; n = len(M); sign = 1; prev = 1
    for k in range(n-1):
        if M[k][k] == 0:
            for r in range(k+1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]; sign = -sign; break
            else:
                return 0
        akk = M[k][k]; rowk = M[k]
        for i in range(k+1, n):
            rowi = M[i]; aik = rowi[k]
            for j in range(k+1, n):
                v = akk*rowi[j] - aik*rowk[j]
                q, r_ = divmod(v, prev); assert r_ == 0
                rowi[j] = q
            rowi[k] = 0
        prev = akk
    return sign*M[n-1][n-1]

def girth(G):
    best = 10**9
    for s in G:
        dist = {s: 0}; par = {s: None}; q = [s]
        for u in q:
            for w in G[u]:
                if w not in dist:
                    dist[w] = dist[u]+1; par[w] = u; q.append(w)
                elif par[u] != w:
                    best = min(best, dist[u]+dist[w]+1)
    return best

def is_nut(G):
    """Exact: bipartite => not nut (x->(xU,-xW) gives 2nd kernel vector unless one side is 0).
    Otherwise nut <=> det A = 0 and det A_{-i} != 0 for all i (Sciriha / standard lemma)."""
    if nx.is_bipartite(G):
        return False
    nodes = sorted(G); n = len(nodes)
    A = [[1 if G.has_edge(i, j) else 0 for j in nodes] for i in nodes]
    if bareiss_det(A) != 0:
        return False
    for i in range(n):
        B = [[A[r][c] for c in range(n) if c != i] for r in range(n) if r != i]
        if bareiss_det(B) == 0:
            return False
    return True

def cert(G):
    n = G.number_of_nodes()
    g = Graph(n, adjacency_dict={v: list(G[v]) for v in G})
    return certificate(g)

if __name__ == "__main__":
    n = int(sys.argv[1]); bins = collections.Counter(); nb = collections.Counter()
    seen = set(); nuts = []
    for fn in sys.argv[2:]:
        for line in open(fn):
            s = line.strip()
            if not s: continue
            G = nx.from_graph6_bytes(s.encode())
            assert G.number_of_nodes() == n and nx.is_connected(G)
            degs = [d for _, d in G.degree()]
            assert min(degs) >= 2 and max(degs) <= 3
            g = girth(G); assert g >= 8
            c = cert(G); assert c not in seen; seen.add(c)
            t = degs.count(3)
            key = (n, g, t); bins[key] += 1
            if is_nut(G):
                nb[key] += 1; nuts.append((s, g))
    for k in sorted(bins):
        print(*k, bins[k], nb[k], sep="\t")
    with open(f"nuts_{n}.txt", "w") as f:
        for s, g in nuts: f.write(f"{s} {g}\n")
    tot8 = sum(bins.values()); tot9 = sum(v for k, v in bins.items() if k[1] >= 9)
    n8 = sum(nb.values()); n9 = sum(v for k, v in nb.items() if k[1] >= 9)
    print(f"#TOTAL n={n} cand>=8 {tot8} cand>=9 {tot9} nuts>=8 {n8} nuts>=9 {n9} nuts==8 {n8-n9}", file=sys.stderr)
