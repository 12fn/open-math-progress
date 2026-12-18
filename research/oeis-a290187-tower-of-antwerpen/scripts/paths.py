# print one optimal top-level decomposition (from the Phi graph) for chosen type pairs
import pickle, heapq, sys
from phi import *
T = read_types("../data/types1.txt")
L = pickle.load(open("../data/L_iter.pkl", "rb"))
def path(sname, tname, m):
    F = L[m-1]
    Td = {t[0]: t for t in T}
    fin = tower_types(T); rod = {nm: tail-2 for nm, p, tail in fin}
    tops_s, low_s = top_decomp(Td[sname], T); tops_t, low_t = top_decomp(Td[tname], T)
    dist = {}; par = {}; pq = []; cnt = 0
    for a in tops_s: heapq.heappush(pq, (0, cnt, ('S', a), None, None)); cnt += 1
    while pq:
        d, _, v, p, lab = heapq.heappop(pq)
        if v in dist: continue
        dist[v] = d; par[v] = (p, lab)
        if v[0] == 'S':
            for (nm, _, _) in fin:
                heapq.heappush(pq, (d + F[(low_s, nm)], cnt, (v[1], nm), v, "%s->%s [%d]" % (low_s, nm, F[(low_s, nm)]))); cnt += 1
        elif v[0] != 'E':
            a, nm = v; k = rod[nm]
            for pi, (i, j) in enumerate(PAIRS):
                if i == k or j == k: continue
                b = MV[a][pi]
                if b >= 0: heapq.heappush(pq, (d + 1, cnt, (b, nm), v, "top %d%d -> %s" % (i+1, j+1, arr_name(b)))); cnt += 1
            for (nm2, _, _) in fin:
                if nm2 != nm: heapq.heappush(pq, (d + F[(nm, nm2)], cnt, (a, nm2), v, "%s->%s [%d]" % (nm, nm2, F[(nm, nm2)]))); cnt += 1
            if a in tops_t: heapq.heappush(pq, (d + F[(nm, low_t)], cnt, ('E',), v, "%s->%s [%d]" % (nm, low_t, F[(nm, low_t)]))); cnt += 1
    v = ('E',); out = []
    while par[v][0] is not None: out.append(par[v][1]); v = par[v][0]
    print("== %s -> %s, m=%d, cost %d" % (sname, tname, m, dist[('E',)]))
    for o in reversed(out): print("    ", o)
names = {t[0]: (arr_name(t[1][0]) if t[1] else "") for t in T}
print(names)
m = int(sys.argv[1])
for s, t in [a.split(",") for a in sys.argv[2:]]: path(s, t, m)
