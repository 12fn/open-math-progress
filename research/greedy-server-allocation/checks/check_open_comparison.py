"""Theorem I (proof.md, section 11), from the definition.  Exact fractions, except that the averaged rate lam_N and y*_N are
bracketed by exact bisection (lower ends are used where a lower bound is needed, upper ends where an upper bound is).
For 150 networks and every allocation:  lam_N <= TH_N <= lam_N N / y*_N;  the changed rule (largest lam_N) has
TH >= (y*_N/N) TH(best);  and y*_N > N - sqrt(N) for N = 1 to 40.  A test, not the proof."""
import sys
import random
from fractions import Fraction as Q
from itertools import combinations
from math import factorial
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
random.seed(77)
SLACK = Q(1)                                   # the factor in lam_N <= TH_N <= SLACK (N/y*_N) lam_N
def L(c, y):
    head = sum(y**k / factorial(k) for k in range(c)); w = y**c / Q(factorial(c)) * c / (c - y); return y + w / (head + w) * y / (c - y)
def bracket(ok, hi, steps=34):                 # largest t in (0,hi) with ok(t); returns lower and upper end
    lo = Q(0); hi = Q(hi)
    for _ in range(steps):
        m = Q(round((lo + hi) / 2 * 2**44), 2**44)
        if ok(m): lo = m
        else: hi = m
    return lo, hi
ystar = {}
for N in range(1, 41):
    lo, hi = bracket(lambda y: L(N, y) <= N, N); ystar[N] = (lo, hi)
    assert lo > 0 and (N - lo)**2 < N, "y*_N > N - sqrt(N)"
    assert N == 1 or lo / N > ystar[N - 1][1] / (N - 1)
def TH(ls, cs, N):
    g = [Q(1)] + [Q(0)] * N
    for l, c in zip(ls, cs):
        t = [Q(1)]
        for n in range(1, N + 1): t.append(t[-1] * l / min(n, c))
        g = [sum(t[k] * g[n - k] for k in range(n + 1)) for n in range(N + 1)]
    return g[N - 1] / g[N]
def rate(ls, cs, N):
    cap = min(Q(c) / l for l, c in zip(ls, cs)); return bracket(lambda t: t < cap and sum(L(c, l * t) for l, c in zip(ls, cs)) <= N, cap)
def changed_rule(ls, C, t):                    # smallest total mean at rate t with C servers, by largest decrease; None if impossible
    cs = [int(l * t) + 1 for l in ls]
    if sum(cs) > C: return None
    for _ in range(C - sum(cs)):
        i = max(range(len(ls)), key=lambda i: L(cs[i], ls[i] * t) - L(cs[i] + 1, ls[i] * t)); cs[i] += 1
    return cs
worst = 9; near = 0; allocations = 0
for trial in range(150):
    M = random.randint(1, 4); N = random.randint(1, 12); C = random.randint(M, M + 5)
    ls = [Q(random.randint(1, 30), random.randint(1, 30)) for _ in range(M)] if trial % 2 else [Q(1)] + [Q(random.randint(20, 40), 10)] * (M - 1)
    def ok(t):
        c = changed_rule(ls, C, t); return c is not None and sum(L(k, l * t) for k, l in zip(c, ls)) <= N
    lo, _ = bracket(ok, Q(C) / sum(ls)); c0 = changed_rule(ls, C, lo); t0 = TH(ls, c0, N); best = 0
    for bars in combinations(range(1, C), M - 1):
        p = (0,) + bars + (C,); cs = [p[i + 1] - p[i] for i in range(M)]; t = TH(ls, cs, N); a, b = rate(ls, cs, N); best = max(best, t)
        assert a <= t, "lam_N <= TH_N"
        assert t * ystar[N][0] <= SLACK * b * N, "TH_N <= (N/y*_N) lam_N"
        allocations += 1
        if M > 1: near = max(near, float(t * ystar[N][0] / (b * N)))
        assert a <= lo * (1 + Q(1, 2**20)), "the rule finds the largest lam_N"
    assert t0 * N >= best * ystar[N][0], "the changed rule"; worst = min(worst, float(t0 / best))
for N in (1, 2, 5, 20):                        # equality for one centre with N servers: TH_N = N/rho, lam_N = y*_N/rho
    a, b = rate([Q(1)], [N], N); assert TH([Q(1)], [N], N) == N and abs(a - ystar[N][0]) < Q(1, 10**8)
print("150 networks,", allocations, "allocations: both bounds hold; largest TH_N y*_N/(N lam_N) with two or more centres %.4f" % near)
print("y*_N/N:", {N: round(float(ystar[N][0] / N), 3) for N in (1, 2, 3, 4, 5, 10, 20, 40)})
print("changed rule: smallest throughput / best throughput %.4f" % worst)
assert f"{worst:.4f}" == "0.9356" and f"{near:.4f}" == "0.9465" and allocations == 1337, (worst, near)
print("CHECK PASSED")
