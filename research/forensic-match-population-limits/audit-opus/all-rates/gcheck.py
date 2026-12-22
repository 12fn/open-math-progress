"""Checks on the two-locus genotype extension: literal enumeration of the transitions at N=2,3; the symbolic F
against a separate rational solve (states with more than 2N gametes removed); the shifted polynomial at points."""
import sys, pickle, random
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import geno
from geno import unpack, image, ev, target, solve
import gpos
T = pickle.load(open(sys.argv[1], 'rb')); d = pickle.load(open(sys.argv[2], 'rb')); num, den = map(gpos.fast, d['F'])
n_ok = 0
for N in (2, 3):
    D = 2*N
    for mode in 'UM':
        par = list(product(range(D), repeat=2)) if mode == 'U' else [(2*i, 2*i+1) for i in range(N)]
        for st, (k, o) in T[mode].items():
            blocks, inv = unpack(st); n = len(inv)
            if n > D or len(par)**n*2**k > 1100000: continue
            slots = [(v, l) for v in range(n) for l in inv[v]]; cnt = Counter()
            for ps in product(par, repeat=n):
                for bits in product((0, 1), repeat=k): cnt[tuple(ps[v][b] for (v, l), b in zip(slots, bits))] += 1
            acc = Counter()
            for key, w in cnt.items(): acc[image(blocks, dict(zip(slots, key)))] += w
            tot = sum(acc.values())
            for h in set(acc) | set(o): assert Q(acc[h], tot) == ev(o.get(h, [Q(0)]), Q(1, D)), (N, mode, st, h)
            n_ok += 1
print('literal enumeration agrees on', n_ok, 'transition rows')
lab = lambda s: sum(m for _, m in s)
def prob(mode, N, u):
    t = {s: v for s, v in T[mode].items() if lab(s) <= 2*N}; c = Q(1, 2*N); q = 1-u; m = {(): Q(1)}
    for k in sorted({v[0] for v in t.values()}):
        ss = [s for s in t if t[s][0] == k]; M = {s: {h: ev(p, c) for h, p in t[s][1].items()} for s in ss}
        for s in ss: assert all(w == 0 or lab(h) <= 2*N for h, w in M[s].items()) and all(w >= 0 for w in M[s].values())
        A = [[(s == h)-q**k*M[s].get(h, 0) for h in ss] for s in ss]
        b = [q**k*sum(w*m[h] for h, w in M[s].items() if h in m and w) for s in ss]
        m.update(zip(ss, solve([list(map(Q, r)) for r in A], b)))
    return sum(w*m[s] for s, w in target(2).items())
def at(P, q, c):
    a = Q(0); cache = {}
    dq, dc = map(int, P.degrees()); qs = [Q(1)]; cs = [Q(1)]
    for _ in range(dq): qs.append(qs[-1]*q)
    for _ in range(dc): cs.append(cs[-1]*c)
    for (i, j), v in P.to_dict().items(): a += int(v)*qs[int(i)]*cs[int(j)]
    return a
random.seed(5); k = 0; mx = 0
for N in (2, 3, 4, 5, 9, 137):
    for q in (Q(1, 7), Q(3, 5), Q(18, 19)):
        F = prob('M', N, 1-q)/prob('U', N, 1-q); assert F == at(num, q, Q(1, 2*N))/at(den, q, Q(1, 2*N)); assert F < 4; k += 1
print('symbolic F = direct rational solve at', k, 'points, incl. N=2,3 with only the states on <= 2N gametes')
P = 4*den-num; dq, dc = map(int, P.degrees()); sh = gpos.shift(P, 4, dq, dc)
for s, x in ((Q(1, 3), Q(2)), (Q(5, 2), Q(1, 7))):
    v = sum(b*s**i*x**j for (i, j), b in sh.items()); D = 4+x
    assert v == (1+s)**dq*D**dc*at(P, 1/(1+s), 1/D)
print('shift identity checked; sign of all', len(sh), 'coefficients:', {b > 0 for b in sh.values()}, '; terms free of x:', sum(e[1] == 0 for e in sh))
