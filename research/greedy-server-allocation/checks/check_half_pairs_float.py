"""The finite part of the Pair Lemma (proof.md, section 10.7), 2 to 39 servers at centre i.  Double precision; shares no
code with check_half_pairs_exact.py and uses other cells and the form (10.9) of the condition P(d).
All sums and products have positive terms only and fewer than 1000 operations each, so every computed number has relative
error < 1e-12; every comparison is asserted with relative margin 1e-9.
Notation: lam = x/y.  A_s = sum_m f_{a+1}(s-m) f_b(m) lam^m,  B_s the same with (a, b+1),  r_s = A_s/B_s.
Every loop has a bound that is a failure, so a wrong input ends with an assertion."""
import sys
from fractions import Fraction as F
from math import factorial, floor
from operator import mul
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
EPS = 1e-9
def mean_queue(y, a):                          # exact L_a(y), rational y < a
    s = sum(y**j / F(factorial(j)) for j in range(a)); w = y**a / F(factorial(a)) * a / (a - y)
    return y + w / (s + w) * y / (a - y)
def ylow(a):                                   # rational y with L_a(y) < 2y, close to the root
    lo, hi = F(a, 2), F(a); assert mean_queue(lo, a) < 2 * lo
    for _ in range(14):
        m = F(round((lo + hi) / 2 * 2**16), 2**16)
        if m < a and mean_queue(m, a) < 2 * m: lo = m
        else: hi = m
    assert mean_queue(lo, a) < 2 * lo and (hi == a or mean_queue(hi, a) >= 2 * hi) and hi - lo < F(1, 256), "the root y_a"
    return lo
def P1(a, b, lam, d):                          # sum_{m<d} u_m >= sum_{k>=1} k u_{d+k}, with u_d = 1
    lo = 0.; t = 1.
    for m in range(d, 0, -1):
        t *= min(m, b) / (lam * (a + 1)); lo += t
        if t > 1e9: break
    hi = 0.; t = 1.
    for k in range(1, a + 1): t *= lam * (a + 1 - k) / min(d + k, b); hi += k * t
    return lo > hi * (1 + EPS)
def smallest_d(a, b, lam):
    for d in range(1, 4 * a + 61):
        if P1(a, b, lam, d): return d
    raise AssertionError("no d found: P1 fails for all d tried, a = %d, b = %d, lam = %.4f" % (a, b, lam))
def seq(c, S):
    v = [1.]
    for n in range(1, S + 1): v.append(v[-1] / min(n, c))
    return v
def ratio(net, lam, s):                        # r_s
    fa, fa1, gb, gb1 = net; p = [lam**m for m in range(s + 1)]
    up = sum(map(mul, map(mul, fa1[s::-1], gb), p)); return up / sum(map(mul, map(mul, fa[s::-1], gb1), p))
if __name__ == "__main__":
    cells = top_b = 0; tight = (9.,)
    for a in range(2, 40):
        y = float(ylow(a)) * (1 - 1e-13); S = 5 * a + 60; b = 1
        while True:
            assert b <= 3 * a + 10, ("the values of b do not end", a)
            lmax = b / (2 * y) * (1 + 1e-13)
            if b >= a and P1(a, b, lmax, b + 1 - a): break         # then all larger b are settled by (10.10)
            net = seq(a, S), seq(a + 1, S), seq(b, S), seq(b + 1, S); stack = [(0., lmax)]
            while stack:
                l1, l2 = stack.pop(); d = smallest_d(a, b, l2); u = floor(2 * y + l1 * y) + 1; good = False
                if a + d - 1 <= u <= S:
                    r = ratio(net, l2, u); g = min(ratio(net, l1, s) for s in range(a + d - 1)) / r - 1; good = g > EPS and r < 1 - EPS
                if good: cells += 1; tight = min(tight, (g, a, b))
                else:
                    assert l2 - l1 > 1e-6 * lmax, ("a cell fails", a, b, l1, l2, d, u)
                    m = (l1 + l2) / 2; stack += [(l1, m), (m, l2)]
            b += 1
        top_b = max(top_b, b - 1)
        if a in (2, 3, 10, 20, 30, 39): print("a =", a, " y_a >", round(y, 5), " cells used for b up to", b - 1, " cells so far", cells, flush=True)
    assert (cells, top_b) == (3443, 86) and tight[1:] == (18, 30) and 9.8e-4 < tight[0] < 9.9e-4, (cells, top_b, tight)
    print("double precision: all", cells, "cells pass; smallest relative margin %.5f" % tight[0], "at a = %d, b = %d" % tight[1:])
    print("CHECK PASSED")
