"""Independent check of the distance definition: BFS over ALL perfect matchings
(adjacency sets) on 2n extremities, with a move = rematch at most k current edges.
Then count one-chromosome genomes Q (rooted circular words) by BFS distance."""
import sys
from itertools import permutations, product, combinations
from collections import Counter, deque

def all_matchings(vs):
    if not vs: yield (); return
    a = vs[0]
    for i in range(1, len(vs)):
        b = vs[i]; rest = vs[1:i]+vs[i+1:]
        for m in all_matchings(rest):
            yield ((a,b),)+m

def canon(edges):
    return tuple(sorted(tuple(sorted(e)) for e in edges))

def genome_adj(circle):
    # extremities: gene i (1-based) tail=2(i-1), head=2(i-1)+1. +i read tail->head.
    adj = []
    m = len(circle)
    for x, y in zip(circle, circle[1:]+circle[:1]):
        out = 2*(abs(x)-1) + (1 if x > 0 else 0)
        inn = 2*(abs(y)-1) + (0 if y > 0 else 1)
        adj.append((out, inn))
    return canon(adj)

def bfs(n, k, bipartite):
    start = genome_adj(tuple(range(1, n+1)))
    dist = {start: 0}
    q = deque([start])
    while q:
        cur = q.popleft(); d = dist[cur]
        for t in range(1, min(k, n)+1):
            for sub in combinations(range(n), t):
                chosen = [cur[i] for i in sub]
                keep = [cur[i] for i in range(n) if i not in sub]
                vs = sorted(v for e in chosen for v in e)
                for m in all_matchings(vs):
                    if bipartite and any((a % 2) == (b % 2) for a, b in m):
                        continue
                    nxt = canon(keep + list(m))
                    if nxt not in dist:
                        dist[nxt] = d+1; q.append(nxt)
    return dist

def rows(n, k, signed, bipartite_inter):
    dist = bfs(n, k, bipartite_inter)
    c = Counter()
    for order in permutations(range(2, n+1)):
        sg = product([-1, 1], repeat=n-1) if signed else [(1,)*(n-1)]
        for s in sg:
            c[dist[genome_adj((1,)+tuple(a*b for a, b in zip(order, s)))]] += 1
    return [c[i] for i in range(max(c)+1)]

if __name__ == "__main__":
    certs = {}
    for name in ["A264614","A264615","A264616","A264617"]:
        certs[name] = {int(l.split()[0]): list(map(int, l.split()[1:])) for l in open(f"../certificates/{name}.txt")}
    lim = {False: int(sys.argv[1]), True: int(sys.argv[2])}
    for name, k, signed in [("A264614",3,False),("A264615",3,True),("A264616",4,False),("A264617",4,True)]:
        for n in range(1, lim[signed]+1):
            for bi in ([False, True] if not signed else [False]):
                r = rows(n, k, signed, bi)
                cert = certs[name][n]
                r2 = r + [0]*(len(cert)-len(r))
                print(name, n, "bipartite-intermediates" if bi else "any-intermediates", r, "OK" if r2 == cert else f"MISMATCH cert={cert}", flush=True)
