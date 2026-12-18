# number of optimal solutions (shortest paths initial -> goal) for small n; HKMP/Minsker report 3 (n=1), 30 (n=2)
import sys
from model import *
for n in range(1, int(sys.argv[1]) + 1):
    s = (A0,) * n; g = (AG,) * n
    dist = {s: 0}; cnt = {s: 1}; fr = [s]
    while fr and g not in dist:
        nx = []
        for x in fr:
            for y, *_ in neighbours(x):
                if y not in dist: dist[y] = dist[x] + 1; cnt[y] = 0; nx.append(y)
                if dist[y] == dist[x] + 1: cnt[y] += cnt[x]
        fr = nx
    print("n=%d  min=%d  optimal solutions=%d" % (n, dist[g], cnt[g]))
