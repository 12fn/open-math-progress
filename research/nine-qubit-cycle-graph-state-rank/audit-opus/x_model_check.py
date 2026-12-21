"""Audit: test the support model of supports.py (section 7) against ground truth.
For every one of the 494 types, build concrete complex product vectors realizing it, then compute
numerically (a) the overlap with T, (b) the exact supports of correct/wrong projections on the
sides 2458, 1457, 2457 in the code's coordinates, and (c) swap overlaps on the 7 X cuts for random
pairs of realized types. Compare to the code's claims:
  - projections(t) must contain the numeric supports (equality for generic realizations),
  - forced(a,b,cut) == True must imply numeric swap overlap != 0,
  - a swap with zero possible contributions must be numerically zero.
"""
import sys, itertools, random
import numpy as np
sys.path.insert(0, '..')
import supports as S

rng = np.random.default_rng(7)
n = 9
X = np.array(list(itertools.product((0, 1), repeat=n)))
T = (-1.0) ** np.array([sum(x[i] * x[(i + 1) % n] for i in range(n)) for x in X])
T = T.reshape((2,) * n)

def zray(b): return np.array([1, 0], complex) if b == 0 else np.array([0, 1], complex)
def xray(b): return np.array([1, (-1) ** b], complex)
def gen():
    while True:
        v = rng.standard_normal(2) + 1j * rng.standard_normal(2)
        return v
Y = [np.array([1, 1j]), np.array([1, -1j])]
def fjoint(p, q):
    return np.array([[(-1) ** (p * b4 + b4 * b5 + q * b5) for b5 in (0, 1)] for b4 in (0, 1)], complex)

def site_vec(sup_axis, sup):
    # sup_axis 'X' or 'Z' with support set sup (singleton -> ray, free -> generic)
    if len(sup) == 1:
        b = next(iter(sup)); return xray(b) if sup_axis == 'X' else zray(b)
    return gen()

def local_vec(fz):
    xs, zs = fz
    if len(xs) == 1: return xray(next(iter(xs)))
    if len(zs) == 1: return zray(next(iter(zs)))
    return None  # free/free: chosen jointly

def joint_h(v4, v5):
    M = np.einsum('a,b->ab', v4, v5)
    return frozenset((p, q) for p in (0, 1) for q in (0, 1) if abs(np.sum(fjoint(p, q) * M)) > 1e-9)

def realize(t, tries=50):
    s, x, u, f, g, v, y, h = t
    vecs = [None] * 9
    vecs[0] = xray(0); vecs[1] = zray(s); vecs[8] = zray(s)
    vecs[2] = site_vec('X', x); vecs[3] = site_vec('Z', u)
    vecs[6] = site_vec('Z', v); vecs[7] = site_vec('X', y)
    a, b = local_vec(f), local_vec(g)
    if a is not None or b is not None:
        if a is None: a = gen()
        if b is None: b = gen()
    else:
        # both free/free: realize the specific h
        miss = [pq for pq in itertools.product((0, 1), repeat=2) if pq not in h]
        if len(miss) == 0:
            a, b = gen(), gen()
        elif len(miss) == 2:
            # p+q fixed -> Y rays; Y4Y5 eigenvalue (-1)^{p+q}
            par = (sum(next(iter(h)))) % 2
            a = Y[0]; b = Y[0] if par == 0 else Y[1]
        else:
            p0, q0 = miss[0]
            a = gen(); F = fjoint(p0, q0)
            w = a @ F  # functional on b
            b = np.array([w[1], -w[0]])
            b = b + 0j
    vecs[4], vecs[5] = a, b
    # sanity: realized supports match the type
    def sup(vv, axis):
        c = vv if axis == 'Z' else np.array([vv[0] + vv[1], vv[0] - vv[1]])
        return frozenset(i for i in (0, 1) if abs(c[i]) > 1e-9)
    real = (sup(vecs[4], 'X'), sup(vecs[4], 'Z')), (sup(vecs[5], 'X'), sup(vecs[5], 'Z'))
    if real != (f, g): return None
    if joint_h(vecs[4], vecs[5]) != h: return None
    return vecs

def prodvec(vecs):
    out = vecs[0]
    for v in vecs[1:]:
        out = np.multiply.outer(out, v)
    return out

def overlap(vecs):
    return np.sum(T * prodvec(vecs))

def coeffs_side(vecs, spec):
    """spec: list of (site, kind) with kind 'X','Z' or 'J' (joint on 4,5 occupying site 4)."""
    out = {}
    singles = [(st, k) for st, k in spec if k in 'XZ']
    M = np.einsum('a,b->ab', vecs[4], vecs[5])
    for bits in itertools.product((0, 1), repeat=len(singles)):
        c = 1
        for (st, k), bb in zip(singles, bits):
            basis = xray(bb) if k == 'X' else zray(bb)
            c = c * (basis @ vecs[st])
        for p, q in itertools.product((0, 1), repeat=2):
            val = c * np.sum(fjoint(p, q) * M)
            yield dict(zip([st for st, _ in singles], bits)), p, q, val

def numeric_projections(vecs):
    res = []
    # 2458: site2 X i, site 8 Z s, joint p q; parity p+s+i; coords (s,i,q)
    for word in range(3):
        outs = [set(), set()]
        if word == 0: spec = [(2, 'X'), (8, 'Z')]
        elif word == 1: spec = [(1, 'Z'), (7, 'X')]
        else: spec = [(2, 'X'), (7, 'X')]
        for d, p, q, val in coeffs_side(vecs, spec):
            if abs(val) < 1e-9: continue
            if word == 0:
                s_, i = d[8], d[2]; outs[p ^ s_ ^ i].add((s_, i, q))
            elif word == 1:
                s_, j = d[1], d[7]; outs[q ^ s_ ^ j].add((s_, j, p))
            else:
                i, j = d[2], d[7]; outs[i ^ j ^ p ^ q].add((i, j, p))
        res.append(outs)
    return res

ts = list(S.states())
assert len(ts) == 494
real = {}
bad_proj = 0; unreal = 0
for idx, t in enumerate(ts):
    vecs = realize(t)
    if vecs is None:
        unreal += 1; continue
    real[idx] = vecs
    ov = overlap(vecs)
    assert abs(ov) > 1e-9, ('admissible type with zero overlap', t)
    num = numeric_projections(vecs)
    code = list(S.projections(t))
    for w in range(3):
        for par in range(2):
            if not set(num[w][par]) <= set(code[w][par]):
                bad_proj += 1
            if set(num[w][par]) != set(code[w][par]):
                bad_proj += 1000
print('types', len(ts), 'realized', len(real), 'unrealizable (by this constructor)', unreal)
print('projection support mismatches (num not subset: +1, not equal: +1000):', bad_proj)

# also: every type NOT admitted by states() must have zero overlap or empty projection
# -> check the converse on random concrete products in the group class
rej = 0; tested = 0
for t in itertools.islice(( S.State(s, x, S.shift(x, s), f, g, S.shift(y, s), y, h)
                            for s, x, y in itertools.product((0, 1), S.choices, S.choices)
                            for f, g, h in S.middle()), None):
    if t in set(ts): continue
    vecs = realize(t)
    if vecs is None: continue
    tested += 1
    ov = overlap(vecs)
    num = numeric_projections(vecs)
    if abs(ov) > 1e-9 and all(num[w][0] for w in range(3)):
        rej += 1
print('rejected-but-realized types tested', tested, '; of which numerically admissible (would be a gap):', rej)

cuts = S.cuts
keys = list(real)
viol_forced = 0; viol_zero = 0; checked = 0
random.seed(3)
pairs = [(a, b) for a in keys for b in keys if a != b]
random.shuffle(pairs)
for a, b in pairs[:60000]:
    ta, tb = ts[a], ts[b]
    for cut in cuts:
        vec = [real[a][i] if i in cut else real[b][i] for i in range(9)]
        ov = overlap(vec)
        fr = S.forced(ta, tb, cut)
        checked += 1
        if fr and abs(ov) < 1e-9:
            viol_forced += 1
        # zero-contribution test
        take = lambda i: ta if i in cut else tb
        s_ = take(1).s
        if s_ != take(8).s:
            if abs(ov) > 1e-9: viol_zero += 1
            continue
        left = S.shift(take(2).x, s_) & take(3).u
        right = S.shift(take(7).y, s_) & take(6).v
        if (4 in cut) == (5 in cut):
            hh = take(4).h
        else:
            f_, g_ = take(4).f, take(5).g
            hh = None if f_ == g_ == (S.free, S.free) else S.bell(f_, g_)
        if hh is not None and sum(p in left and q in right for p, q in hh) == 0 and abs(ov) > 1e-9:
            viol_zero += 1
print('swap overlaps checked', checked, '; forced-but-zero', viol_forced, '; zero-predicted-but-nonzero', viol_zero)
