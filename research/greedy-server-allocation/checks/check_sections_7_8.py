"""Sections 7 and 8, second program; shares no code with check_two_centres.py.
Two centres: throughput from integer normalising constants; the numbers Delta_n are found by solving the Poisson equation
(1) from the other end (n = N downwards), not from their definition.  Tested: 0 < Delta_n < 1 and the order in n, the effect
of a server at either centre, both gain formulas (5), Proposition 7.1, the strict form used in section 8, and the
statement that every best addition to an optimal allocation is optimal, for every optimal allocation and every tie.
Equal workloads: M = 2 to 5 centres, all allocations, the rule with all ties.  A test, not the proof."""
import sys, random
from fractions import Fraction as F
from itertools import product
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")

def weights(num, den, c, N):
    """prod_{j<=n} (num/den)/min(j,c), times (den * something)^N, as integers"""
    top = [1]
    for j in range(N, 0, -1): top.append(top[-1] * den * min(j, c))
    top.reverse()
    return [x * num**n for n, x in enumerate(top)]

seen = dict.fromkeys(("systems", "deltas", "gain 1", "gain 2", "concave 1", "concave 2", "supermodular", "strict", "optimal pairs", "ties"), 0)
class System:
    def __init__(s, r1, r2, a, b, N):
        x, y = weights(*r1, a, N), weights(*r2, b, N)
        z = [x[n] * y[N - n] for n in range(N + 1)]; total = sum(z)
        s.law = [F(v, total) for v in z]
        s.down = [F(r1[1], r1[0]) * min(n, a) for n in range(N + 1)]; s.up = [F(r2[1], r2[0]) * min(N - n, b) for n in range(N + 1)]
        s.T = sum(p * d for p, d in zip(s.law, s.down)); assert s.T == sum(p * u for p, u in zip(s.law, s.up))
        # (1): D_n(1-Delta_n) + U_n Delta_{n+1} = T, solved for Delta_n from n = N down to 1; n = 0 is then a test
        d = [None] * (N + 2); nxt = F(0)
        for n in range(N, 0, -1): d[n] = 1 - (s.T - s.up[n] * nxt) / s.down[n]; nxt = d[n]
        assert s.up[0] * d[1] == s.T
        s.delta = d[1:N + 1]
        assert all(0 < v < 1 for v in s.delta) and all(v >= w for v, w in zip(s.delta, s.delta[1:]))
        seen["systems"] += 1; seen["deltas"] += N

rng = random.Random(20261224)
def workload(): return rng.choice(((1, 1), (rng.randint(1, 30), rng.randint(1, 30)), (rng.randint(1, 5), rng.randint(1, 400))))
for case in range(120):
    N = rng.choice((1, 2, 3, 5, 8, 11, 17)); r1 = workload(); r2 = r1 if case % 4 == 0 else workload(); X = 6
    q = {(a, b): System(r1, r2, a, b, N) for a in range(1, X + 2) for b in range(1, X + 2)}; T = lambda a, b: q[a, b].T
    al, be = F(r1[1], r1[0]), F(r2[1], r2[0])
    for a, b in product(range(1, X + 1), repeat=2):
        s, e, u = q[a, b], q[a + 1, b], q[a, b + 1]
        assert all(v <= w for v, w in zip(s.delta, e.delta)) and all(v >= w for v, w in zip(s.delta, u.delta)), "(4)"
        assert e.T - s.T == al * sum(e.law[n] * (1 - s.delta[n - 1]) for n in range(a + 1, N + 1)); seen["gain 1"] += 1
        assert u.T - s.T == be * sum(u.law[n] * s.delta[n] for n in range(0, N - b)); seen["gain 2"] += 1
        assert T(a + 1, b + 1) - T(a, b + 1) >= T(a + 1, b) - T(a, b), "supermodular"; seen["supermodular"] += 1
        if a > 1:
            x = T(a + 1, b) - T(a, b); y = T(a, b) - T(a - 1, b); assert x <= y and (x < y) == (a <= N); seen["concave 1"] += 1
        if b > 1:
            x = T(a, b + 1) - T(a, b); y = T(a, b) - T(a, b - 1); assert x <= y and (x < y) == (b <= N); seen["concave 2"] += 1
        if a > 1 and b > 1 and min(a, b) <= N:
            assert T(a + 1, b - 1) + T(a - 1, b + 1) < 2 * T(a, b), "strict"; seen["strict"] += 1
    for C in range(2, X + 1):
        best = max(T(a, C - a) for a in range(1, C)); after = max(T(a, C + 1 - a) for a in range(1, C + 1))
        for a in range(1, C):
            if T(a, C - a) == best:
                g = max(T(a + 1, C - a), T(a, C + 1 - a)); assert g == after, "best addition"
                seen["optimal pairs"] += 1; seen["ties"] += T(a + 1, C - a) == T(a, C + 1 - a)
print("two centres:", seen)
assert seen["systems"] == 120 * 49 and seen["gain 1"] == seen["gain 2"] == seen["supermodular"] == 120 * 36
assert seen["concave 1"] == seen["concave 2"] == 120 * 30 and (seen["strict"], seen["optimal pairs"], seen["ties"]) == (2035, 945, 542)

# ---- section 8: all workloads 1
def constants(c, N):
    g = [F(1)] + [F(0)] * N
    for m in c:
        f = [F(1)]
        for n in range(1, N + 1): f.append(f[-1] / min(n, m))
        g = [sum(g[j] * f[n - j] for j in range(n + 1)) for n in range(N + 1)]
    return g[N - 1] / g[N]
runs = strict = free = 0
def partitions(C, M, low=1):
    if M == 1: yield (C,); return
    for x in range(low, C // M + 1):
        for r in partitions(C - x, M - 1, x): yield (x,) + r
for M, Cmax in ((2, 12), (3, 13), (4, 13), (5, 13)):
    for N in range(1, 9):
        th = {}
        def v(c):
            c = tuple(sorted(c))
            if c not in th: th[c] = constants(c, N)
            return th[c]
        ends = {(1,) * M}
        for C in range(M, Cmax + 1):
            top = max(v(c) for c in partitions(C, M)); k, extra = divmod(C, M)
            assert v((k,) * (M - extra) + (k + 1,) * extra) == top, "balanced is best"
            assert all(v(c) == top for c in ends), "the rule is best"
            new = set()
            for c in ends:
                o = {i: v(c[:i] + (c[i] + 1,) + c[i + 1:]) for i in range(M)}; m = max(o.values()); a = min(c)
                if N > k:                                  # strict preference for a centre with the fewest servers
                    assert all((o[i] == m) == (c[i] == a) for i in o); strict += 1
                else: free += 1
                new |= {tuple(sorted(c[:i] + (c[i] + 1,) + c[i + 1:])) for i in o if o[i] == m}
            ends = new; runs += 1
print("equal workloads: allocations checked for", runs, "(M, N, C);", strict, "strict steps,", free, "free steps")
assert runs == 8 * (11 + 11 + 10 + 9) and (strict, free) == (235, 360), (strict, free)
print("CHECK PASSED")
