"""Checks 1 + r/ln(1-r) < silence share < (1-r)/(-ln r), computed from the definitions of the information terms.
Inputs are exact rationals; logs are outward-rounded intervals (mpmath iv). Every comparison is certified by intervals."""
import sys, random
from fractions import Fraction as F
if not __debug__: sys.exit("refusing to run with python -O: the assertions are the check")
from mpmath import iv, mp, mpf, quad, log as mlog
iv.dps = 50; mp.dps = 50

def I(q): return iv.mpf(q.numerator) / iv.mpf(q.denominator)
def D(Q, P):                       # Kullback-Leibler divergence, definition
    s = iv.mpf(0)
    for q, p in zip(Q, P):
        if q: s += I(q) * iv.log(I(q / p))
    return s
def terms(r, Q0, Q1):              # source notation: I0 and Iss, per spike (eqs 4, 18, 19)
    assert sum(Q0) == 1 == sum(Q1) and min(Q0) >= 0 and min(Q1) >= 0
    P = [r * a + (1 - r) * b for a, b in zip(Q1, Q0)]
    return I((1 - r) / r) * D(Q0, P), D(Q1, P)
def mutual(r, Q0, Q1):             # I(s;r) from the joint table, independent route
    s = iv.mpf(0)
    for a, b in zip(Q1, Q0):
        ps = r * a + (1 - r) * b
        for pj, pr in ((r * a, r), ((1 - r) * b, 1 - r)):
            if pj: s += I(pj) * iv.log(I(pj / (ps * pr)))
    return s
def share(r, Q0, Q1):
    i0, iss = terms(r, Q0, Q1); return i0 / (i0 + iss)
lo = lambda r: 1 + I(r) / iv.log(I(1 - r))
hi = lambda r: I(1 - r) / -iv.log(I(r))
lt = lambda a, b: a.b < b.a        # certified strict inequality of intervals

def dist(rng, n):
    while True:
        k = rng.choice([1, 3, 30, 1000])
        w = [rng.randint(0, k) ** rng.choice([1, 1, 4]) for _ in range(n)]
        if sum(w): return [F(x, sum(w)) for x in w]

rng = random.Random(20261223); n = 0; best = 9; mutant_hits = {"rho instead of lo": 0, "1-rho/2 as hi": 0}
while n < 20000:
    m = rng.randint(2, 8); r = F(rng.randint(1, 999), 1000); Q0, Q1 = dist(rng, m), dist(rng, m)
    if Q0 == Q1: continue
    i0, iss = terms(r, Q0, Q1); tot = i0 + iss
    assert tot.a > 0
    s = i0 / tot
    assert lt(lo(r), s) and lt(s, hi(r)) and lt(I(r / 2), s), (r, Q0, Q1)
    if n % 20 == 0:                # identity (19): I0 + Iss = I(s;r)/rho, and total <= entropy of the response
        d = tot - mutual(r, Q0, Q1) / I(r); assert d.a <= 0 <= d.b and d.b - d.a < 1e-35
        h = -I(r) * iv.log(I(r)) - I(1 - r) * iv.log(I(1 - r)); assert (tot * I(r)).a <= h.b
    mutant_hits["rho instead of lo"] += not lt(I(r), s) and lt(s, I(r))
    mutant_hits["1-rho/2 as hi"] += lt(I(1 - r / 2), s)
    n += 1
assert n == 20000 and mutant_hits["rho instead of lo"] > 1000, mutant_hits
print("random tests passed:", n, "| draws that refute 'share >= rho':", mutant_hits["rho instead of lo"])

RS = [F(1, 1000), F(1, 100), F(1, 20), F(1, 10), F(1, 5), F(1, 2), F(4, 5), F(9, 10), F(99, 100), F(999, 1000)]
caught = 0
for r in RS:
    assert lt(I(r / 2), lo(r)) and lt(lo(r), I(r)) and lt(I(r), hi(r))
    for k in (1, 2, 4, 8, 12):
        d = F(1, 10 ** k); a, b = [d, 1 - d], [F(0), F(1)]
        s = share(r, a, b); assert lt(lo(r), s) and lt(s, lo(r) + I(d))          # explicit rate of the proof
        t = share(r, b, a); assert lt(t, hi(r)) and lt(hi(r) - I(d), t)
    # mutants: constants moved by one part in 10^6 must be refuted by the d = 1e-12 members of the family
    assert lt(share(r, a, b), lo(r) * I(F(1000001, 1000000))); assert lt(hi(r) * I(F(999999, 1000000)), share(r, b, a)); caught += 2
    # first-order term: share = lo + eps*rho*(rho-lo)/(2(1-rho)L) + O(eps^2), eps = (1-rho)d = P(never-spiking stimulus)
    L = -iv.log(I(1 - r)); e = I((1 - r) * d); c1 = I(r) * (I(r) - lo(r)) / (2 * I(1 - r) * L)
    q = (share(r, a, b) - lo(r)) / e / c1; assert abs(q - 1).b < 1e-6, (r, q)
assert caught == 20
print("near-extremal families passed; mutated constants refuted:", caught)

# continuous stimuli: P uniform on (0,1), P(spike|s) = s^k, so rho = 1/(k+1)
for k in (1, 2, 5, 20):
    r = mpf(1) / (k + 1)
    S = (1 - r) * quad(lambda s: (1 - s**k) / (1 - r) * mlog((1 - s**k) / (1 - r)), [0, .5, 1])
    TT = r * quad(lambda s: s**k / r * mlog(s**k / r), [0, .5, 1]); s = S / (S + TT)
    assert 1 + r / mlog(1 - r) < s < (1 - r) / -mlog(r); print("continuous k=%d rho=%.4f share=%.6f" % (k, r, s))

table = {"0.01": ("0.0050", "0.2150"), "0.05": ("0.0252", "0.3171"), "0.1": ("0.0509", "0.3909"),
         "0.2": ("0.1037", "0.4971"), "0.5": ("0.2787", "0.7213"), "0.9": ("0.6091", "0.9491")}
for x, (a, b) in table.items():
    r = F(x); A, B = lo(r), hi(r)
    assert abs(A - iv.mpf(a)).b <= 5.0001e-5 and abs(B - iv.mpf(b)).b <= 5.0001e-5, (x, A, B); print(x, a, b)
print("ALL CHECKS PASSED")
