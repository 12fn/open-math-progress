"""Literal enumeration of parental draws and bits (no partitions, no symmetry) at small N, versus model.py."""
import pickle, sys
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
from model import canon, ev
T = pickle.load(open(sys.argv[1], 'rb')); n_ok = 0
for N in (1, 2, 3):
    D = 2*N
    for mode in 'UM':
        parents = list(product(range(D), repeat=2)) if mode == 'U' else [(2*i, 2*i+1) for i in range(N)]
        for g in T[mode]:
            n = 1+max(b for a, b in g); k = len(g)
            if n > D or len(parents)**n*4**k > 700000: continue
            acc = defaultdict(int); tot = 0
            for ps in product(parents, repeat=n):
                for bits in product((0, 1), repeat=2*k):
                    es = []
                    for i, (a, b) in enumerate(g):
                        x, y = ps[a][bits[2*i]], ps[b][bits[2*i+1]]
                        if x != y: es.append((min(x, y), max(x, y)))
                    acc[tuple(sorted(es))] += 1; tot += 1
            o = defaultdict(int)
            for e, w in acc.items(): o[canon(e)] += w
            for h in set(o) | set(T[mode][g]):
                assert Q(o.get(h, 0), tot) == ev(T[mode][g].get(h, [Q(0)]), Q(1, D)), (N, mode, g, h)
            n_ok += 1
print('literal enumeration agrees for', n_ok, '(N, scheme, graph) cases')
