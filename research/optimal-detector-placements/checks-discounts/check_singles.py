"""Numerical tests of Proposition 7 in discounts-and-large-numbers.md (floats, not a proof).  Standard library only.
No local search is used here: for a prescribed share x of single detectors the best remaining shares solve a separable
concave problem with an order constraint, which pooling of neighbours solves.
 1  the lemma k_n <= (d/2)(1-p^(n-1)) and the last inequality of step 4, exact fractions
 2  the exact value V of random placements stays below W1 + C/M (step 1)
 3  the best shares by W1 have c_1 = min(1, log 2/mu)
 4  at M = 10^8 the exact V of the placement built from those shares beats the bound for every placement whose share
    of single detectors is off by 0.02 or more (sizes up to 200)
 --plant  test 3 must fail with 0.70 in place of log 2
usage: check_singles.py [--plant]"""
import random, sys
from fractions import Fraction as Q
from math import comb, exp, expm1, log, log1p

def k(s, d):                                   # Pr(Bin(s,d) >= 2)/s
    return (1 - (1 - d) ** s - s * d * (1 - d) ** (s - 1)) / s

def lemma():
    n = 0
    for a in range(1, 40):
        d = Q(a, 40); p = 1 - d
        for s in range(1, 40):
            assert k(s, d) <= d / 2 * (1 - p ** (s - 1)); n += 1
            step4 = k(2, d) - k(s + 1, d) + d / 2 * (p - p ** s)
            assert step4 == d / 2 * (1 - p ** s) - k(s + 1, d) and (s == 1 or step4 >= 0)
    print("1. lemma and step 4:", n, "exact cases")

def V(cnt, f, d):
    """N(1-P_e) with an empty site; cnt: size -> number of sites.  Sum over the possible likelihood ratios."""
    ev = sorted(((a * log(d / f) + (s - a) * log((1 - d) / (1 - f)), s, comb(s, a) * f ** a * (1 - f) ** (s - a))
                 for s in cnt for a in range(s + 1)), reverse=True)
    gone = dict.fromkeys(cnt, 0.0); total = 0.0; low = 0.0          # low = log Pr(no site reached this level yet)
    for l, s, w in ev:
        if l <= 0:
            break
        old = log1p(-gone[s]); gone[s] += w
        step = cnt[s] * (log1p(-gone[s]) - old)
        total += exp(l + low) * -expm1(step); low += step
    return total + exp(low)

def W1(al, d, mu):
    p = 1 - d; S = max(al); c = 0.0; r = 0.0
    for u in range(1, S + 1):
        c += al.get(u, 0.0)
        r += (d * p ** (u - 1) if u < S else p ** (S - 1)) * exp(-mu * c)
    return sum(a * k(s, d) for s, a in al.items()) + d / mu * (1 - r)

def bound():
    rng = random.Random(11); n = 0; worst = 1e9
    for M in (200, 2000, 10 ** 5, 10 ** 6):
        for d in (.1, .3, .72, .95):
            for mu in (.5, 1., 3., 8.):
                f = mu / M; p = 1 - d
                if f > .1 or f >= d:
                    continue
                C = 1 + d / mu * M * p * f / (d - f) + d / mu * mu * mu / d      # sum_u d p^(u-1) u = 1/d
                for _ in range(15):
                    left = M; cnt = {}
                    for s in rng.sample(range(1, rng.choice((4, 9, 25))), 3):
                        x = rng.randint(0, left // s)
                        if x: cnt[s] = x; left -= s * x
                    if left: cnt[1] = cnt.get(1, 0) + left
                    slack = W1({s: s * x / M for s, x in cnt.items()}, d, mu) + C / M - V(cnt, f, d) / M
                    assert slack > -1e-11, (M, d, mu, cnt, slack)
                    worst = min(worst, slack * M); n += 1
    print(f"2. V/M <= W1 + C/M at {n} random placements, least slack {worst:.3f}/M")

def chain(d, mu, first=None, S=200):
    """best cumulative shares c_1<=...<=c_S=1; F_s'(y) = k_s-k_(s+1) + d^2 p^(s-1) e^(-mu y); c_1 fixed if given"""
    p = 1 - d; lo = 0.0 if first is None else first; blocks = []
    def best(A, B):                            # maximiser of the concave function with derivative A + B e^(-mu y) on [lo,1]
        if A >= 0: return 1.0
        if -A >= B: return lo
        return min(1.0, max(lo, log(B / -A) / mu))
    for s in range(1 if first is None else 2, S):
        blocks.append([k(s, d) - k(s + 1, d), d * d * p ** (s - 1), 1])
        while len(blocks) > 1 and best(*blocks[-2][:2]) >= best(*blocks[-1][:2]):
            a = blocks.pop(); blocks[-1] = [x + y for x, y in zip(blocks[-1], a)]
    c = [] if first is None else [first]
    for A, B, m in blocks: c += [best(A, B)] * m
    c.append(1.0)
    return {s: c[s - 1] - (c[s - 2] if s > 1 else 0.0) for s in range(1, S + 1) if s == S or c[s - 1] > (c[s - 2] if s > 1 else 0)}

CASES = [(d, mu) for d in (.1, .3, .5, .72, .95) for mu in (.5, 1., 2., 5.)]
def shares(const):
    for d, mu in CASES:
        c1 = chain(d, mu).get(1, 0.0)
        assert abs(c1 - min(1, const / mu)) < 1e-9, (d, mu, c1)
    print("3. share of single detectors = min(1, log 2/mu) in the limit problem:", len(CASES), "cases")

def finite(M=10 ** 8):
    least = 1e9
    for d, mu in CASES:
        f = mu / M; p = 1 - d; al = chain(d, mu); x = al.get(1, 0.0)
        cnt = {s: int(a * M / s) for s, a in al.items()}
        cnt[1] = cnt.get(1, 0) + M - sum(s * n for s, n in cnt.items())
        v = V({s: n for s, n in cnt.items() if n}, f, d) / M
        C = 1 + d / mu * M * p * f / (d - f) + mu
        for y in (x - .02, x + .02):           # the best W1 for a given c_1 is concave in c_1, so the ends are enough
            if 0 <= y <= 1:
                gap = v - W1(chain(d, mu, y), d, mu) - C / M
                assert gap > 0, (d, mu, y, gap)
                least = min(least, gap)
    print(f"4. M = {M}: placements with a share off by 0.02 or more are worse, {len(CASES)} cases, least gap {least * M:.1f}/M")

if __name__ == "__main__":
    if "--plant" in sys.argv:
        try: shares(.70)
        except AssertionError as e: print("caught: 0.70 in place of log 2", e.args[0])
        else: sys.exit("NOT CAUGHT")
    else:
        lemma(); bound(); shares(log(2)); finite(); print("ALL PASSED")
