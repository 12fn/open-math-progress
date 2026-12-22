"""Auditor's own derivation of the moment equations from the paper's verbal model.

A gamete at time t has two parental gametes; every locus copies one of them (fair bit),
survives unmutated w.p. 1-u.  U: the two parents are iid uniform on D labels.
M: uniform perfect matching of the labels, gamete picks a uniform couple.
State: loopless multigraph; an edge ij = one locus that must match between gametes i and j.
E prod K_e = r^k * sum_h T[g][h] E prod K'_h.

T[g] is returned as {h: [coeffs in c]} exact Fractions, c=1/D.
"""
import sys
from fractions import Fraction as Q
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product
from multiprocessing import Pool

@lru_cache(None)
def canon_comp(edges):
    vs = sorted({v for e in edges for v in e}); n = len(vs)
    best = None
    for p in permutations(range(n)):
        m = dict(zip(vs, p))
        t = tuple(sorted(tuple(sorted((m[a], m[b]))) for a, b in edges))
        if best is None or t < best: best = t
    return best

@lru_cache(None)
def canon(edges):
    """canonical form of a loopless multigraph (sorted tuple of edges)"""
    left = list(edges); comps = []
    while left:
        comp = [left.pop()]; vs = set(comp[0])
        grew = True
        while grew:
            grew = False
            for e in list(left):
                if e[0] in vs or e[1] in vs:
                    left.remove(e); comp.append(e); vs |= set(e); grew = True
        m = {v: i for i, v in enumerate(sorted(vs))}
        comps.append(canon_comp(tuple(sorted(tuple(sorted((m[a], m[b]))) for a, b in comp))))
    comps.sort(key=lambda t: (len(t), t))
    out = []; o = 0
    for t in comps:
        out += [(a+o, b+o) for a, b in t]; o += 1+max(b for a, b in t)
    return tuple(out)

def graphs(k):
    cur = {()}
    for _ in range(k):
        new = set()
        for g in cur:
            n = 1+max([b for a, b in g], default=-1)
            for a in range(n+1):
                for b in range(a+1, n+2):
                    new.add(canon(tuple(sorted(g+((a, b),)))))
        cur = new
    return sorted(cur)

def pmul(a, b):
    r = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
def ev(p, c):
    s = Q(0)
    for a in reversed(p): s = s*c+a
    return s

def finish(g, half, lab):
    es = []
    for i in range(len(g)):
        a, b = lab[2*i], lab[2*i+1]
        if a != b: es.append((a, b) if a < b else (b, a))
    m = {}
    es2 = tuple(sorted(es))
    return canon(es2)

def trans(arg):
    g, mode = arg
    k = len(g); n = 1+max(b for a, b in g)
    half = [[] for _ in range(n)]
    for i, (a, b) in enumerate(g):
        half[a].append(2*i); half[b].append(2*i+1)
    out = defaultdict(lambda: [Q(0)])
    lab = [None]*(2*k)
    cnt = Counter()
    if mode == 'M':
        # vertex -> block (couple); each half-edge copies member 0/1 by its own bit.
        # P(specific set partition of vertices into s couples) = (N)_s / N^n.
        def rec(v, s):
            if v == n:
                cnt[finish(g, half, lab), n, s] += 1; return
            for b in range(s+1):
                for bits in product((0, 1), repeat=len(half[v])):
                    for h, t in zip(half[v], bits): lab[h] = 2*b+t
                    rec(v+1, max(s, b+1))
        # reduce by symmetry: in a new couple first bit may be fixed to 0 (factor 2)
        def rec2(v, s, w):
            if v == n:
                cnt[finish(g, half, lab), n, s] += w; return
            d = len(half[v])
            for b in range(s+1):
                for bits in (product((0, 1), repeat=d) if b < s else ((0,)+t for t in product((0, 1), repeat=d-1))):
                    for h, t in zip(half[v], bits): lab[h] = 2*b+t
                    rec2(v+1, max(s, b+1), w*(2 if b == s else 1))
        rec2(0, 0, 1)
        for (h, v, s), w in cnt.items():
            p = [Q(w, 4**k)]
            for j in range(s): p = pmul(p, [Q(1), Q(-2*j)])     # (N-j)/N = 1-2jc
            p = [Q(0)]*(v-s)+[x*2**(v-s) for x in p]            # N^-(v-s) = (2c)^(v-s)
            out[h] = padd(out[h], p)
    else:
        def rec(v, used, slots, w):
            if v == n:
                cnt[finish(g, half, lab), slots, used] += w; return
            d = len(half[v])
            # split half-edges in two slots; unused slot is irrelevant
            for bits in ((0,)+t for t in product((0, 1), repeat=d-1)):
                two = 1 in bits
                for x in range(used+1):
                    u1 = max(used, x+1)
                    if not two:
                        for h in half[v]: lab[h] = x
                        rec(v+1, u1, slots+1, 2*w)
                    else:
                        for y in range(u1+1):
                            for h, t in zip(half[v], bits): lab[h] = y if t else x
                            rec(v+1, max(u1, y+1), slots+2, 2*w)
        rec(0, 0, 0, 1)
        for (h, sl, us), w in cnt.items():
            p = [Q(w, 4**k)]
            for j in range(us): p = pmul(p, [Q(1), Q(-j)])
            p = [Q(0)]*(sl-us)+p
            out[h] = padd(out[h], p)
    return g, mode, {h: p for h, p in out.items() if any(p)}

def table(kmax, procs=8):
    gs = [g for k in range(1, kmax+1) for g in graphs(k)]
    jobs = [(g, m) for g in gs for m in 'UM']
    T = {'U': {}, 'M': {}}
    with Pool(procs) as P:
        for g, m, o in P.imap_unordered(trans, sorted(jobs, key=lambda a: -max(b for _, b in a[0]))):
            T[m][g] = o
    return T

if __name__ == '__main__':
    import pickle, time
    k = int(sys.argv[1]); t = time.time()
    T = table(k)
    print('graphs per order', [len(graphs(i)) for i in range(1, k+1)], 'sec', time.time()-t)
    for m in 'UM':
        for g, o in T[m].items():
            for c in (Q(1,20), Q(1,24), Q(1,7*2)):
                assert sum(ev(p, c) for p in o.values()) == 1
    print('row sums are 1')
    pickle.dump(T, open(sys.argv[2], 'wb'))
