"""The procedure actually described in section 6 of the paper, on given metrics: fix ONE order, read
d_i = D[i,i+1], take only the class(es) S_i optimal for that five-tuple, return the best true travel.
usage: section6.py paper.txt < metrics (15 ints per line)"""
import sys, itertools as it
ED = list(it.combinations(range(6), 2)); ix = {}
for e, (i, j) in enumerate(ED): ix[i, j] = ix[j, i] = e
cls = {}
for l in open(sys.argv[1]):
    a = l.split(); cls.setdefault(tuple(map(int, a[0].split(','))), set()).add(tuple(map(int, a[-1])))
for l in sys.stdin:
    D = list(map(int, l.split())); out = []
    for p in it.permutations(range(6)):
        E = [D[ix[p[i], p[j]]] for i, j in ED]; g = [E[ix[i, i+1]] for i in range(5)]
        c = {s: sum(x*y for x, y in zip(s, g)) for s in cls}; m = min(c.values())
        t = [sum(x*y for x, y in zip(v, E)) for s in cls if c[s] == m for v in cls[s]]
        out.append((sum(g), min(t), max(t), p))
    short = min(o[0] for o in out)
    print(D, '\n  best over all 720 orders', min(o[1] for o in out), '; worst order', max(o[1] for o in out),
          '; identity order (best, worst schedule)', next(o[1:3] for o in out if o[3] == tuple(range(6))),
          '; shortest-path orders', sorted({o[1] for o in out if o[0] == short}))
