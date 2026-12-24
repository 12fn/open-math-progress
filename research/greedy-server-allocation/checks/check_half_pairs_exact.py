"""The finite part of the Pair Lemma (proof.md, section 10.7), 2 to 39 servers at centre i.  Exact fractions; shares no
code with check_half_pairs_float.py.  Everything is computed from the state weights of the two-centre network with s jobs.
Network A: servers (a+1, b).  Network B: servers (a, b+1).  Loads 1 (centre i) and lam (centre j).
Y < y_a is rational, close to the root y_a of L_a(y) = 2y; both sides of the root are tested, in two ways.
Checked on every cell l1 <= lam <= l2; the cells cover 0 < lam <= b/(2Y):
 (1) at lam = l2 and s = a+d the mean of (a+1-n_i)^+ in network A is <= 1  (so TH_t(A) >= a >= TH_t(B) for t >= a+d);
 (2) with u = floor(2Y + l1 Y) + 1:  u >= a+d-1, r_u = G_A(u)/G_B(u) at l2 is < 1 and < r_s at l1 for all s < a+d-1;
and for the first b >= a not treated by cells, that (1) holds with a+d = b+1.  Every loop has a bound that is a failure."""
import sys
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")

@lru_cache(None)
def denom(c, n):                               # prod_{j<=n} min(j,c)
    return 1 if n == 0 else denom(c, n - 1) * min(n, c)
@lru_cache(None)
def coeffs(ci, cj, s):                         # integers w[n_j] and a common denominator: weights of (s-n_j, n_j) at lam = 1
    ds = [denom(ci, s - m) * denom(cj, m) for m in range(s + 1)]; l = lcm(*ds); return [l // x for x in ds], l
def G(ci, cj, s, p, q):                        # q^s * partition function at lam = p/q, as (integer, denominator)
    w, l = coeffs(ci, cj, s); t = 0; qp = 1
    for x in reversed(w): t = t * p + x * qp; qp *= q      # sum_m w_m p^m q^(s-m)
    return t, l
def ratio(a, b, s, lam):
    x, l = G(a + 1, b, s, lam.numerator, lam.denominator); y, k = G(a, b + 1, s, lam.numerator, lam.denominator)
    return Q(x * k, y * l)
def idle_ok(a, b, s, lam):                     # E_A (a+1-n_i)^+ <= 1 with s jobs
    p, q = lam.numerator, lam.denominator; w, _ = coeffs(a + 1, b, s); num = den = 0; pp = 1
    for m in range(s + 1):
        t = w[m] * pp * q**(s - m); pp *= p; den += t; num += t * max(a + 1 - (s - m), 0)
    return num <= den
def open_mean_below(a, y):                     # is the M/M/a mean at load y below 2y?  sums written out with the tail
    head = [y**j / Q(denom(a, j)) for j in range(a)]; top = y**a / Q(denom(a, a)); r = y / a
    mass = sum(head) + top / (1 - r); mean = sum(j * h for j, h in enumerate(head)) + top * (a / (1 - r) + r / (1 - r)**2)
    return mean < 2 * mass * y
def wait(a, y):                                # probability of waiting, from the recursion for the Erlang loss probability
    loss = Q(1)
    for k in range(1, a + 1): loss = y * loss / (k + y * loss)
    return a * loss / (a - y * (1 - loss))

STEP = Q(1, 1024)
def root_below(a):
    Y = Q(a) - STEP
    while not open_mean_below(a, Y): Y -= STEP; assert Y > 0, "no root found"
    assert wait(a, Y) < a - Y and (Y + STEP == a or wait(a, Y + STEP) >= a - Y - STEP), "the root y_a"
    return Y

if __name__ == "__main__":
    n = top_b = 0
    for a in range(2, 40):
        Y = root_below(a); b = 1
        while True:
            assert b <= 3 * a + 10, ("the values of b do not end", a)
            top = Q(b) / (2 * Y)
            if b >= a and idle_ok(a, b, b + 1, top): break         # then all larger b are settled by (10.10)
            width = top / 8; pos = Q(0)
            while pos < top:
                l1 = pos; l2 = min(top, pos + width); d = 1
                while not idle_ok(a, b, a + d, l2): d += 1; assert d <= 4 * a + 40, ("no d found", a, b)
                u = (2 * Y + l1 * Y).__floor__() + 1; ok = u >= a + d - 1
                if ok:
                    ru = ratio(a, b, u, l2); ok = ru < 1 and all(ru < ratio(a, b, s, l1) for s in range(a + d - 1))
                if ok: pos = l2; n += 1; width = min(width * 2, top / 8)
                else: width /= 2; assert width > top / 10**6, ("a cell fails", a, b, float(l1), float(l2))
            b += 1
        top_b = max(top_b, b - 1); coeffs.cache_clear()
        if a in (2, 3, 10, 20, 30, 39): print("a =", a, " Y =", float(Y), " cells used for b up to", b - 1, " cells so far", n, flush=True)
    assert (n, top_b) == (13744, 86), (n, top_b)
    print("exact: all", n, "cells pass, a = 2 to 39; the largest b treated by cells is", top_b)
    print("CHECK PASSED")
