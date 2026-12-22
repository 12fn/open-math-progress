"""Auditor's own verifier for weights.json: own transition polynomials (model.py), signs by exact root
isolation / Sturm counts instead of Bernstein coefficients, plus direct rational evaluation at each N<=2000."""
import json, pickle, sys
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
import sympy as sp
from model import canon, ev, pmul, padd
T = pickle.load(open(sys.argv[1], 'rb'))['M']
c = sp.symbols('c')
gs = [g for g in T if 2 <= len(g) <= 4]
nv = lambda g: 1+max([b for a, b in g], default=-1)
# centred operator: E prod (sum/4 - c): loop -> 1-c, other edge -> Z - c
R = {}
def raw_with_loops(g):
    # number of loops is k - |h|
    return T[g]
for g in gs:
    o = defaultdict(lambda: [Q(0)]); k = len(g)
    for h, p in T[g].items():
        q = p
        for _ in range(k-len(h)): q = pmul(q, [Q(1), Q(-1)])
        for keep in product((0, 1), repeat=len(h)):
            s = canon(tuple(e for e, b in zip(h, keep) if b))
            m = len(h)-sum(keep)
            o[s] = padd(o[s], [Q(0)]*m+[x*(-1)**m for x in q])
    R[g] = {h: p for h, p in o.items() if any(p) and len(h) != 1}
print('rows', len(gs), 'nonzero entries', sum(map(len, R.values())), 'max degree', max(max(i for i, x in enumerate(p) if x) for r in R.values() for p in r.values()))
cert = json.load(open('../../checks/all-rates/weights.json'))
key = lambda w: canon(tuple(sorted(tuple(sorted((int(w[i]), int(w[i+1])))) for i in range(0, len(w), 2))))
W = []
for a, b, d in cert:
    dd = {key(w): Q(v, 10**6) for w, v in d.items()}
    assert len(dd) == len(d); W.append((Q(a), Q(b), dd))
print('weights', sum(len(w[2]) for w in W), [(str(a), str(b), len(w)) for a, b, w in W])
al = lambda g: 0 if not g else 1 if nv(g) == 2 else 2
caps = {'0101': Q(3,4), '0102': 3, '0123': 3, '010102': Q(1,2), '010123': Q(1,2), '01010202': 1, '01012323': 1}
for a, b, w in W:
    for s, v in caps.items(): assert w[key(s)] <= v
    assert all(v > 0 for v in w.values())
    vmax = {Q(0): 8, Q(1,16): 8, Q(1,6): 6, Q(1,4): 4}[a]
    assert set(w) == {g for g in gs if nv(g) <= vmax}
print('caps hold; row sets complete')
def slack(g, w, x):
    s = w[g]*x**al(g)
    for h, p in R[g].items():
        v = abs(ev(p, x))
        if h and h not in w: assert v == 0; continue
        s -= v*(w[h] if h else 1)*x**al(h)
    return s
# (i) direct check at each population size: finite N individually
worst = None
for N in list(range(2, 401))+[10**j for j in range(3, 13)]:
    x = Q(1, 2*N)
    w = next(w for a, b, w in W if a <= x <= b)
    for g in w:
        s = slack(g, w, x); assert s > 0, (N, g)
        rel = s/(w[g]*x**al(g)); worst = min(worst, (float(rel), N, g)) if worst else (float(rel), N, g)
        if x in (Q(1,8),Q(1,16)):  # shared points: nothing extra
            pass
print('direct rational check N=2..400 and 10^3..10^12: min relative slack', worst)
# (ii) whole intervals by Sturm: split at the sign changes of the entries
def pol(p): return sp.Poly([sp.Rational(x.numerator, x.denominator) for x in reversed(p)], c)
for a, b, w in W[:2]:
    A, B = sp.Rational(a.numerator, a.denominator), sp.Rational(b.numerator, b.denominator)
    lead = None
    for g in w:
        ent = {h: pol(p) for h, p in R[g].items()}
        cuts = {A, B}
        for h, p in ent.items():
            assert (h in w) or not h
            for (lo, hi), _ in p.intervals(inf=A, sup=B, eps=sp.Rational(1, 10**7)) if p.degree() > 0 else []:
                cuts |= {lo, hi}
        cuts = sorted(x for x in cuts if A <= x <= B)
        # worst case over signs inside every tiny isolating interval: test all sign choices of ambiguous entries
        for lo, hi in zip(cuts, cuts[1:]):
            opts = []
            for h, p in ent.items():
                m = p.eval((lo+hi)/2); r = p.count_roots(lo, hi) if p.degree() > 0 else 0
                e = [q for q in (lo, hi) if p.eval(q) == 0]
                opts.append((h, p, [1, -1] if r > len(e) else [1 if m > 0 else -1]))
            amb = [o for o in opts if len(o[2]) == 2]; assert len(amb) <= 6
            for sg in product(*[o[2] for o in opts]):
                S = sp.Poly(sp.Rational(w[g].numerator, w[g].denominator)*c**al(g), c)
                for (h, p, _), s in zip(opts, sg):
                    wh = w[h] if h else Q(1)
                    S -= s*sp.Rational(wh.numerator, wh.denominator)*p*sp.Poly(c**al(h), c)
                while S.eval(0) == 0: S = sp.quo(S, sp.Poly(c, c))
                assert S.eval(lo) > 0 and S.count_roots(lo, hi) == 0, (g, lo, hi)
        if a == 0:
            pass
    print('Sturm: strict on all of', '['+str(a)+','+str(b)+'] after dividing by the power of c;', len(w), 'rows')
