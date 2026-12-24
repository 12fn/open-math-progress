"""Second program for sections 10.3, 10.6 and 10.8 of proof.md, from the definitions; shares no code with the others.
(a) Lemma 4 (throughput concave in the number of jobs): exact, small networks; and its coupling table: the rates of each
    system add up, the states stay in S, and min(k_1, k_2) never falls;
(b) one server at centre i: TH_s(2,b) >= TH_s(1,b+1) for loads (1, lam), 0 < lam <= b/(K-1), K = 2: exact, b <= 14, s <= 60;
    equal only for s = 1 or b = lam = 1.  (K y is the bound for the mean number of jobs; 1/K is the guarantee.)
(c) 40, 41, 50, 60 servers: monotonicity from a+d-1 on and the Pair Lemma, from the two-centre network, double precision.
(a) and (c) are tests.  (b) tests the inequality for finitely many lam; the proof is on paper."""
import sys
import random
from fractions import Fraction as Q
from math import floor
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
K = Q(2)
random.seed(5)
def table(load, c, S):
    t = [Q(1)]
    for n in range(1, S + 1): t.append(t[-1] * load / min(n, c))
    return t
def mix(u, v): return [sum(u[k] * v[n - k] for k in range(n + 1)) for n in range(len(u))]
def thr(loads, servers, S):
    g = [Q(1)] + [Q(0)] * S
    for l, c in zip(loads, servers): g = mix(g, table(Q(l), c, S))
    return [Q(0)] + [g[n - 1] / g[n] for n in range(1, S + 1)]
for _ in range(400):
    M = random.randint(1, 4); t = thr([Q(random.randint(1, 30), random.randint(1, 9)) for _ in range(M)], [random.randint(1, 5) for _ in range(M)], 14)
    assert all(t[n] - t[n - 1] >= t[n + 1] - t[n] >= 0 for n in range(1, 14)), "concave"
# state p = extra jobs at centre 1 of X, Y, Z relative to W; events = (systems that move, rate) for departures from centre 1
def events(d1, d2):
    return {(1, 1, 2): [("XZ", d2), ("YZ", d2), ("XYZ", d1 - d2)],
            (1, 1, 1): [("XYZ", d1)],
            (1, 0, 1): [("XZ", d1)],
            (0, 1, 1): [("YZ", d1)],
            (0, 0, 1): [("Z", d1)],
            (0, 0, 0): []}
moves = 0; STATES = list(events(1, 0))
for d1 in range(0, 6):
    for d2 in range(0, d1 + 1):
        for p, ev in events(d1, d2).items():
            for i, name in enumerate("XYZ"):
                assert sum(r for e, r in ev if name in e) == [0, d1, d1 + d2][p[i]], ("coupling table: a wrong rate", p, name)
            for e, r in ev:
                if r == 0: continue
                q = tuple(p[i] - (n in e) for i, n in enumerate("XYZ")); assert q in STATES, "the state leaves S"
                dk = ("X" in e) + ("Y" in e) - ("Z" in e); s = p[0] + p[1] - p[2]      # s = k_2 - k_1
                assert abs(s) <= 1 and min(dk, s) >= min(0, s), "the minimum falls"; moves += 1
            assert (1 - p[0], 1 - p[1], 2 - p[2]) in STATES                            # centre 2 is the mirror image
assert moves == 125, moves
print("(a) 400 networks: throughput concave in the number of jobs; coupling table:", moves, "moves, all allowed")
cases = 0
for b in range(1, 15):
    top = b / (K - 1)
    for lam in [top, 99 * top / 100, 9 * top / 10, 3 * top / 4, top / 2, top / 7]:
        A = thr([1, lam], [2, b], 60); B = thr([1, lam], [1, b + 1], 60)
        for s in range(1, 61):
            assert A[s] >= B[s], ("one server: the ratio r_s rises", b, float(lam), s); cases += 1
            if A[s] == B[s]: assert s == 1 or (b == 1 and lam == 1), (b, lam, s)
print("(b) one server at centre i:", cases, "cases, the ratio r_s never rises")
def fl(load, c, S):
    t = [1.]
    for n in range(1, S + 1): t.append(t[-1] * load / min(n, c))
    return t
low = 9; cnt = short = 0
for a in (40, 41, 50, 60):
    for b in list(range(1, 12)) + list(range(12, 3 * a + 10, 7)):
        for fr in (1, .8, .5, .2, .03):
            lam = fr * b / (2 * (a - 1)); xi = lam * (a + 1); d = 2
            while d < 1.25 * xi + 1.5: d += 1
            S = 3 * a + 2 * b + 80; h = .9 * a                     # both loads scaled by .9a: no underflow, same r
            fa = fl(h, a, S); fa1 = fl(h, a + 1, S); gb = fl(h * lam, b, S); gb1 = fl(h * lam, b + 1, S)
            r = [sum(fa1[s - m] * gb[m] for m in range(s + 1)) / sum(fa[s - m] * gb1[m] for m in range(s + 1)) for s in range(S + 1)]
            for s in range(a + d, S + 1): assert r[s] <= r[s - 1] * (1 + 1e-11), (a, b, lam, s)
            u = floor((2 + lam) * (a - 1)) + 1
            if a + d <= b + 1: short += 1; assert all(r[s] <= r[s - 1] * (1 + 1e-11) for s in range(1, S + 1))
            else: assert u >= a + d - 1 and r[u] < min(r[:a + d - 1]) and r[u] < 1; low = min(low, min(r[:a + d - 1]) / r[u])
            cnt += 1
print("(c) 40, 41, 50 and 60 servers:", cnt, "cases;", short, "with a+d <= b+1; smallest min r_s / r_u in the others %.3f" % low)
assert cases == 5040 and cnt == 635 and 0 < short < cnt and 1.63 < low < 1.64, (cases, cnt, short, low)
print("CHECK PASSED")
