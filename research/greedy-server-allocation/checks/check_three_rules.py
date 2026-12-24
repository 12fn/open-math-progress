"""Three rules side by side on 700 small random networks with a fixed seed (proof.md, sections 10.10 and 11).
 greedy    one machine at a time where TH_N rises most (worst case over ties);
 averaged  the allocation with the largest rate lam_N of the averaged model (the changed rule of section 11);
 simple    the smallest largest workload per machine, max rho_i/c_i (worst case over ties).
Checked for every allocation, exact fractions, with b = max rho_i/c_i and D = sum rho_i:
   N/(D+(N-1)b) <= TH_N <= min(N/D, 1/b)  (section 10.10);   lam_N <= TH_N  and  TH_N y_low <= N lam_N  (Theorem I).
The choice of the averaged rule is certified: at a rational rate t its mean total is < N and that of all others is > N.
The printed losses are those of these 700 networks, nothing more."""
import sys
import random
from fractions import Fraction as Q
from itertools import combinations
from math import factorial
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
random.seed(1224)
def wait(c, y):
    v = Q(1)
    for k in range(1, c + 1): v = y * v / (k + y * v)
    return c * v / (c - y * (1 - v))
def L(c, y): return y + wait(c, y) * y / (c - y)
def total(ls, cs, t): return None if any(l * t >= c for l, c in zip(ls, cs)) else sum(L(c, l * t) for l, c in zip(ls, cs))
def above(ls, cs, t, N): v = total(ls, cs, t); return v is None or v > N
def TH(ls, cs, N):
    g = [Q(1)] + [Q(0)] * N
    for l, c in zip(ls, cs):
        t = [Q(1)]
        for n in range(1, N + 1): t.append(t[-1] * l / min(n, c))
        g = [sum(t[k] * g[n - k] for k in range(n + 1)) for n in range(N + 1)]
    return g[N - 1] / g[N]
def ylow(N):                                   # y < y*_N, within 1/4096
    y = next(Q(k, 4096) for k in range(4096 * N - 1, 0, -1) if L(N, Q(k, 4096)) < N); return y
YL = {N: ylow(N) for N in range(1, 9)}
low = {"greedy": (Q(1),), "averaged": (Q(1),), "simple": (Q(1),)}; missed = dict.fromkeys(low, 0); count = ties = averaged_worse = 0
for trial in range(700):
    M = random.randint(2, 4); N = random.randint(2, 8); C = random.randint(M + 1, M + 5); kind = trial % 3
    if kind == 0: ls = [Q(random.randint(1, 40)) for _ in range(M)]
    elif kind == 1: ls = [Q(random.randint(1, 40))] + [Q(random.randint(36, 40))] * (M - 1)
    else: ls = [Q(40)] + [Q(random.randint(1, 8)) for _ in range(M - 1)]
    every = [tuple(q - p for p, q in zip((0,) + bars, bars + (C,))) for bars in combinations(range(1, C), M - 1)]
    th = {c: TH(ls, c, N) for c in every}; best = max(th.values()); D = sum(ls)
    # greedy, all ties
    level = {(1,) * M}
    for _ in range(C - M):
        new = set()
        for c in level:
            o = [c[:i] + (c[i] + 1,) + c[i + 1:] for i in range(M)]; v = [TH(ls, x, N) for x in o]; new |= {x for x, y in zip(o, v) if y == max(v)}
        level = new
    result = {"greedy": min(th[c] for c in level)}
    # simple
    slow = {c: max(l / k for l, k in zip(ls, c)) for c in every}; m = min(slow.values()); result["simple"] = min(th[c] for c in every if slow[c] == m)
    # averaged: bisect the rate until exactly one allocation has mean total < N; equal workloads can tie: take the worst
    lo, hi = Q(0), max(Q(C) / D, Q(1)); left = every
    for _ in range(40):
        t = Q(round((lo + hi) / 2 * 2**60), 2**60); ok = [c for c in left if not above(ls, c, t, N)]
        if ok:
            lo = t; left = ok
            if len(left) == 1: break
        else: hi = t
    if len(left) > 1:                          # the same servers up to exchanging stations with equal workload
        ties += 1; assert len({tuple(sorted(zip(ls, c))) for c in left}) == 1, ("undecided", ls, C, N, left)
    assert all(above(ls, c, lo, N) for c in every if c not in left) and not above(ls, left[0], lo, N), "the choice of the averaged rule"
    result["averaged"] = th[left[0]]; averaged_worse += result["averaged"] < result["greedy"]
    for c in every:
        T = th[c]; b = slow[c]; count += 1
        assert T <= min(Q(N) / D, 1 / b) and T * (D + (N - 1) * b) >= N, "the bounds of 10.10"
        assert above(ls, c, T * (1 + Q(1, 10**9)), N) , "lam_N <= TH_N"
        t = T * YL[N] / N; assert not above(ls, c, t, N), "TH_N <= (N/y*_N) lam_N"
    for k, v in result.items():
        missed[k] += v < best
        if v / best < low[k][0]: low[k] = (v / best, tuple(map(int, ls)), N, C, "best %.6f" % float(best))
    assert 2 * min(result.values()) >= best, "at least half"
print("700 networks,", count, "allocations, all bounds hold")
for k, v in low.items(): print("  %-8s misses the best in %3d networks; largest loss %.2f %%" % (k, missed[k], 100 * float(1 - v[0])), v[1:])
print("the averaged rule is worse than greedy in", averaged_worse, "networks;", ties, "ties between equal stations")
assert missed == {"greedy": 0, "averaged": 101, "simple": 223} and averaged_worse == 101 and count == 10174, (missed, averaged_worse, count)
assert [f"{100 * float(1 - low[k][0]):.2f}" for k in ("averaged", "simple")] == ["7.05", "22.57"], "the printed losses"
print("CHECK PASSED")
