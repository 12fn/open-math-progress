"""Second derivation of every two-locus genotype transition row, compared with geno.py at 12 population sizes
(more than the degree in c). Different route: choose all bits first, list the parental slots (U) or gametes (M),
run over set partitions of that list into equal names with weight (falling factorial)/(size)^(length), then merge by union-find."""
import sys, pickle
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from multiprocessing import Pool
import geno
NS = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 1000]
def rgs(n):
    def go(p, k):
        if len(p) == n: yield tuple(p), k; return
        for a in range(k+1): yield from go(p+[a], max(k, a+1))
    yield from go([], 0)
def fall(a, k):
    r = 1
    for i in range(k): r *= a-i
    return r
def name(copies, group, where):
    """copies: list of (locus, block); where: their new gametes. Blocks meeting at one gamete and locus fuse."""
    out = [[], []]
    for l in (0, 1):
        par = {b: b for (m, b) in copies if m == l}
        def f(b):
            while par[b] != b: b = par[b]
            return b
        seen = {}
        for (m, b), w in zip(copies, where):
            if m != l: continue
            if w in seen: par[f(b)] = f(seen[w])
            else: seen[w] = b
        g = {}
        for (m, b), w in zip(copies, where):
            if m == l: g.setdefault(f(b), set()).add(w)
        out[l] = [s for s in g.values() if len(s) > 1]
    return out
def row(a):
    mode, st = a; copies, home, v = [], [], 0
    for ty, mult in st:
        for _ in range(mult):
            for l in (0, 1):
                if ty[l]: copies.append((l, ty[l])); home.append(v)
            v += 1
    raw = Counter(); k = len(copies)
    for bits in product((0, 1), repeat=k):
        if mode == 'U':
            slots = sorted(set(zip(home, bits))); pos = [slots.index(z) for z in zip(home, bits)]
            for p, m in rgs(len(slots)): raw[tuple(p[i] for i in pos), len(slots), m] += 1
        else:
            for p, m in rgs(v): raw[tuple(2*p[h]+b for h, b in zip(home, bits)), v, m] += 1
    acc = Counter()
    for (w, n, m), z in raw.items(): acc[geno.from_blocks(name(copies, None, w)), n, m] += z
    res = []
    for N in NS:
        size = 2*N if mode == 'U' else N; d = Counter()
        for (h, n, m), z in acc.items(): d[h] += Q(z*fall(size, m), 2**k*size**n)
        res.append({h: x for h, x in d.items() if x})
    return mode, st, res
if __name__ == '__main__':
    T = pickle.load(open(sys.argv[1], 'rb')); n = deg = 0
    jobs = sorted([(m, s) for m in 'UM' for s in T[m]], key=lambda a: -sum(x[1] for x in a[1]))
    with Pool(6, maxtasksperchild=4) as P:
        for mode, st, res in P.imap_unordered(row, jobs):
            o = T[mode][st][1]
            for N, d in zip(NS, res):
                e = {h: geno.ev(p, Q(1, 2*N)) for h, p in o.items()}; assert {h: x for h, x in e.items() if x} == d, (mode, st, N)
            for p in o.values(): deg = max(deg, max(i for i, x in enumerate(p) if x))
            n += 1
    assert deg < len(NS); print('all', n, 'genotype rows agree at', len(NS), 'values of N; largest degree in c', deg)
