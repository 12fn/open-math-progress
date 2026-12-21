"""Audit: ground-truth test of the zsupports.py model (section 9).
Realize every one of the 714 support types with concrete complex vectors (Z+ at site 0, sites 1..8
in bases X,Z,X,Z,Z,X,Z,X; singleton = basis ray, free = generic), then
 - original overlap must be nonzero for every type,
 - projections(t) must equal the numeric supports of correct/wrong parts on all 12 check sides,
 - on random swaps over the 7 Z cuts: hits==1 => numeric overlap != 0, hits==0 => == 0.
"""
import sys, itertools, random
import numpy as np
sys.path.insert(0, '..')
import zsupports as Z

rng = np.random.default_rng(11)
n = 9
X = np.array(list(itertools.product((0, 1), repeat=n)))
T = ((-1.0) ** np.array([sum(x[i] * x[(i + 1) % n] for i in range(n)) for x in X])).reshape((2,) * n)
bases = 'XZXZZXZX'
def ray(ax, b):
    return np.array([1, 0], complex) if (ax == 'Z' and b == 0) else (
        np.array([0, 1], complex) if ax == 'Z' else np.array([1, (-1) ** b], complex))
def realize(t):
    v = [np.array([1, 0], complex)]
    for k in range(8):
        s = t[k]
        if len(s) == 1:
            v.append(ray(bases[k], next(iter(s))))
        else:
            v.append(rng.standard_normal(2) + 1j * rng.standard_normal(2))
    v[2] = v[1].copy() if False else v[2]
    return v
def overlap(v):
    out = v[0]
    for w in v[1:]:
        out = np.multiply.outer(out, w)
    return np.sum(T * out)
def coef(vec, ax, b):
    return ray(ax, b) @ vec  # basis is orthogonal and real: support of expansion
def num_proj(v, A, active):
    good, bad = set(), set()
    sites = [int(i) for i in A]
    for p in itertools.product((0, 1), repeat=len(sites)):
        c = 1
        for s, b in zip(sites, p):
            c *= coef(v[s], bases[s - 1], b)
        if abs(c) > 1e-9:
            par = sum(p[A.index(i)] for i in active) % 2
            (good, bad)[par].add(p)
    return good, bad

ts = list(Z.states())
assert len(ts) == 714
reals = []
mism = 0
for t in ts:
    # sites 1,2 must carry the same bit (a,a): realize independently per site, supports equal by type
    v = realize(t)
    assert abs(overlap(v)) > 1e-9, t
    code = list(Z.projections(t))
    for (A, active, _), (g, b) in zip(Z.checks, code):
        ng, nb = num_proj(v, A, active)
        if ng != g or nb != b:
            mism += 1
    reals.append(v)
print('types', len(ts), 'projection mismatches', mism)
viol1 = viol0 = checked = 0
random.seed(5)
for _ in range(40000):
    i, j = random.randrange(714), random.randrange(714)
    for A in Z.cuts:  # 0-based site indices into 1..8
        vec = [reals[i][0]] + [reals[i][p + 1] if p in A else reals[j][p + 1] for p in range(8)]
        h = Z.hits(tuple(ts[i][p] if p in A else ts[j][p] for p in range(8)))
        ov = overlap(vec)
        checked += 1
        if h == 1 and abs(ov) < 1e-9: viol1 += 1
        if h == 0 and abs(ov) > 1e-9: viol0 += 1
print('swaps checked', checked, '; hits==1 but zero:', viol1, '; hits==0 but nonzero:', viol0)
