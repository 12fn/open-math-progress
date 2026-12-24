"""Theorem H on networks where the greedy rule is NOT optimal.  Exact arithmetic.
Networks: the examples of the page with three stations (3 to 15 jobs, from checks/table_N3_59.txt, and three more), the
same with a fourth, tiny station, the workloads (1-1/N^2, 2, 2) with 7 machines, and the 101 stations of Theorem D.
For each network with 3 or 4 stations the rule is followed with all ties, all allocations of C machines are listed, and
 (1) the rule misses the best allocation;
 (2) FACTOR times the best throughput is reached by the rule and by every allocation that no single move improves;
 (3) the exchange step: for every allocation and every i, j with E n_i > 2 rho_i T and rho_j T < b/2 (station j has b+1
     machines) moving one machine from j to i is a strict gain.
The losses here are small, so (2) is far from tight: no network with a loss near 1/2 is known.  A test, not the proof."""
import sys
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from math import lcm
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
FACTOR = Q(1, 2); LIGHT = Q(1, 2)              # the guarantee; the bound rho_j T < LIGHT * b of the exchange step

class Network:                                 # integers: the weight of n jobs at a station is multiplied by S^n
    def __init__(s, loads, N, C):
        s.N = N; s.memo = {}; d = lcm(*(x.denominator for x in loads)); s.unit = lcm(*range(1, C + 1))
        s.r = loads; s.whole = [int(x * d) for x in loads]; s.f = {}
    def factor(s, i, c):
        if (i, c) not in s.f:
            t = [1]
            for n in range(1, s.N + 1): t.append(t[-1] * s.whole[i] * (s.unit // min(n, c)))
            s.f[i, c] = t
        return s.f[i, c]
    def look(s, c):                            # throughput and mean numbers of jobs
        if c not in s.memo:
            fs = [s.factor(i, x) for i, x in enumerate(c)]; N = s.N; means = []; values = set()
            for i, f in enumerate(fs):
                o = [1] + [0] * N
                for k, g in enumerate(fs):
                    if k != i: o = times(o, g)
                w = [f[n] * o[N - n] for n in range(N + 1)]; G = sum(w); means.append(Q(sum(n * x for n, x in enumerate(w)), G))
                values.add(Q(sum(min(n, c[i]) * x for n, x in enumerate(w)), G) / s.r[i])
            assert sum(means) == N and len(values) == 1, "the throughput is the same seen from every station"
            s.memo[c] = (values.pop(), means)
        return s.memo[c]
    def T(s, c): return s.look(c)[0]
def times(u, v): return [sum(u[k] * v[n - k] for k in range(n + 1)) for n in range(len(u))]
def add(c, i, d=1): return c[:i] + (c[i] + d,) + c[i + 1:]

seen = dict.fromkeys(("networks", "allocations", "stuck", "stuck, not optimal", "exchange steps", "moves that lose"), 0); low = Q(1)
def examine(loads, N, C):
    global low
    net = Network([Q(x) for x in loads], N, C); M = len(loads); level = {(1,) * M}
    for _ in range(C - M):
        new = set()
        for c in level:
            o = [add(c, i) for i in range(M)]; top = max(map(net.T, o)); new |= {x for x in o if net.T(x) == top}
        level = new
    every = [tuple(q - p for p, q in zip((0,) + bars, bars + (C,))) for bars in combinations(range(1, C), M - 1)]
    best = max(map(net.T, every)); rule = min(map(net.T, level)); low = min(low, rule / best)
    assert rule < best, ("here the rule is optimal", loads, N, C)
    assert rule >= FACTOR * best, "the factor, for the rule"
    seen["networks"] += 1; seen["allocations"] += len(every)
    for c in every:
        T, mean = net.look(c); stuck = True
        for j in range(M):
            if c[j] == 1: continue
            for i in range(M):
                if i == j: continue
                after = net.T(add(add(c, j, -1), i)); stuck &= after <= T
                if mean[i] > 2 * net.r[i] * T and net.r[j] * T < LIGHT * (c[j] - 1):
                    assert after > T, "the exchange step"; seen["exchange steps"] += 1
                else: seen["moves that lose"] += after < T
        if stuck:
            assert T >= FACTOR * best, "the factor, for an allocation that no move improves"
            seen["stuck"] += 1; seen["stuck, not optimal"] += T < best


# ---- one station with workload 50 and 100 with workload 157, 580 jobs.  Integers: the weight of n jobs is multiplied by
# 12^n, which clears all denominators for at most 4 machines per station.  The generating function of a station is a
# polynomial of degree c-1 divided by 1 - r z, r = 12 load/c.  Heavy stations: {machines: how many stations}.
LI, HE, JOBS = 50, 157, 580
def station(g, load, c, copies=1):             # g times the weights of so many equal stations
    t = [1]
    for n in range(1, c): t.append(t[-1] * 12 * load // n); assert t[-1] * n == t[-2] * 12 * load
    r = 12 * load // c; assert r * c == 12 * load
    p = [t[0]] + [t[n] - r * t[n - 1] for n in range(1, c)]
    for _ in range(copies):
        g = [sum(p[k] * g[n - k] for k in range(min(n, c - 1) + 1)) for n in range(JOBS + 1)]
        for n in range(1, JOBS + 1): g[n] += r * g[n - 1]
    return g
def big(light, heavy):                         # throughput; mean number of jobs at the light and at a heavy station of each kind
    one = [1] + [0] * JOBS; rest = one
    for c, k in heavy.items(): rest = station(rest, HE, c, k)
    G = station(rest, LI, light); mean = lambda f, o: Q(sum(n * f[n] * o[-1 - n] for n in range(JOBS + 1)), G[-1])
    m = {"light": mean(station(one, LI, light), rest)}
    for c in heavy:
        o = station(one, LI, light)
        for d, k in heavy.items(): o = station(o, HE, d, k - (d == c))
        m[c] = mean(station(one, HE, c), o)
    assert m["light"] + sum(k * m[c] for c, k in heavy.items()) == JOBS
    return Q(12 * G[-2], G[-1]), m

if __name__ == "__main__":
    for line in (Path(__file__).parent / "table_N3_59.txt").read_text().splitlines():
        v = line.split()
        if v[0] != "#" and int(v[0]) <= 15: examine(tuple(map(int, v[1:4])), int(v[0]), int(v[4]))
    examine((1100, 1101, 3000), 3, 6); examine((4825, 9999, 10000), 10, 7)
    for N in (16, 20): examine((1 - Q(1, N * N), 2, 2), N, 7)
    for w, N, C in (((55, 56, 152), 3, 6), ((12, 34, 65), 4, 8), ((1100, 1101, 3000), 3, 6)): examine(w + (Q(1, 100),), N, C + 1)
    print("the rule misses the best in all", seen["networks"], "networks; its smallest throughput / best %.5f" % low)
    print("  ", {k: v for k, v in seen.items() if k != "networks"})
    print("   (stuck: no single move improves the allocation; in these networks all of them are optimal)")
    assert tuple(seen.values()) == (20, 959, 20, 0, 1072, 2468), seen
    a, _ = big(2, {4: 99, 3: 1}); b, _ = big(1, {4: 100}); print("101 stations: the rule reaches %.6f of the better allocation" % (a / b))
    assert f"{float(a / b):.6f}" == "0.959064", "the loss of 4.0936 %"
    assert a >= FACTOR * b, "the factor, for 101 stations"
    used = 0
    for light, heavy, after in ((3, {3: 100}, (2, {4: 1, 3: 99})), (3, {4: 98, 3: 2}, (2, {4: 99, 3: 1})), (2, {3: 100}, (1, {4: 1, 3: 99}))):
        T, mean = big(light, heavy); hyp = mean[3] > 2 * HE * T and LI * T < LIGHT * (light - 1)
        moved = big(*after)[0]; used += hyp
        print("  light station %d, others %s: E n > 2 rho T there: %s; rho T at the light one %.3f; the move is a %s"
              % (light, heavy, mean[3] > 2 * HE * T, LI * T, "gain" if moved > T else "loss"))
        if hyp: assert moved > T, "the exchange step, 101 stations"
    assert used == 2, used
    print("CHECK PASSED")
