#!/usr/bin/env python3
"""Exact check of the six inequalities in all-block-designs.md (Theorem E), the integer minima they
use, altered inputs that must be refused, and an exact test on random designs.
Standard library only; integers and Fractions, no floats.  Shares no code with ext_all_designs.py."""
import json, os, random
from fractions import Fraction as Q
from check import trace_inverse, here

# ---------- polynomials in s, lowest degree first ----------
def trim(a):
    a = [Q(x) for x in a]
    while len(a) > 1 and a[-1] == 0: a.pop()
    return a
def plus(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])
def times(a, b):
    r = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return trim(r)
def remainder(a, b):
    a = trim(a)
    while len(a) >= len(b) and a != [0]:
        c, k = a[-1] / b[-1], len(a) - len(b)
        a = trim([x - c * b[i - k] if i >= k else x for i, x in enumerate(a)][:-1] or [0])
    return a
def roots_from_zero(p):
    """Number of distinct real roots of p in [0, infinity), by Sturm's theorem."""
    p = trim(p)
    if p == [0]: raise SystemExit("zero polynomial")
    zero = 0
    while p[0] == 0: p, zero = p[1:], 1
    if len(p) == 1: return zero
    chain = [p, trim([i * c for i, c in enumerate(p)][1:])]
    while True:
        r = remainder(chain[-2], chain[-1])
        if r == [0]: break
        chain.append([-x for x in r])
    def changes(v):
        v = [x for x in v if x != 0]; return sum(x * y < 0 for x, y in zip(v, v[1:]))
    return zero + changes([c[0] for c in chain]) - changes([c[-1] for c in chain])

class Frac:                                             # quotient of two polynomials
    def __init__(f, n, d=(1,)): f.n, f.d = trim(n), trim(d)
    def __add__(f, g): return Frac(plus(times(f.n, g.d), times(g.n, f.d)), times(f.d, g.d))
    def __sub__(f, g): return f + Frac([-x for x in g.n], g.d)
    def at(f, x):
        v = lambda a: sum(c * Q(x)**i for i, c in enumerate(a)); return v(f.n) / v(f.d)
    def positive(f):                                    # for every real s >= 0
        return roots_from_zero(f.n) == 0 and roots_from_zero(f.d) == 0 and f.at(0) > 0

def spectrum_sum(spec):
    r = Frac([0])
    for mu, k in spec: r = r + Frac([k], [mu, 1])
    return r
SYLVESTER = spectrum_sum([(39, 16), (42, 10), (44, 9)])

# ---------- the bounds of the proof ----------
def least_squares(total, count):
    """Least sum of squares of `count` integers with the given sum: all within one of each other."""
    a, extra = divmod(total, count); return (count - extra) * a * a + extra * (a + 1)**2
def trace_only(T): return Frac([35 * 35], [T, 35])
def bound1(T, squares, M):                              # all eigenvalues <= M
    m = Q(T, 35); base = [m, 1]
    return Frac([35], base) + Frac([squares - Q(T * T, 35)], times(times(base, base), [M, 1]))
def bound2(T, M):                                       # largest eigenvalue >= M > T/35
    if not M > Q(T, 35): raise SystemExit("bound (2) used outside its range")
    return Frac([1], [M, 1]) + Frac([34 * 34], [T - M, 34])

def test_least_squares():
    for n in range(1, 6):                               # exhaustive check by dynamic programming
        best = {0: 0}
        for _ in range(n):
            nxt = {}
            for t, v in best.items():
                for x in range(0, 13):
                    if t + x <= 12: nxt[t + x] = min(nxt.get(t + x, 10**9), v + x * x)
            best = nxt
        assert all(best[t] == least_squares(t, n) for t in range(13))

test_least_squares()
diag = least_squares(1438, 36); off = least_squares(719, 630)
assert (diag, off, diag + 2 * off) == (57442, 897, 59236)
assert least_squares(720, 630) == 900
SQ1438 = diag + 2 * off
def sq1440(dev): return 25 * (36 * 64 + dev) + 2 * 900  # dev = sum (r_i - 8)^2
# deviations from 8 have sum 0: largest 1 gives dev >= 2; largest D >= 2 gives dev >= D^2 + D >= 6
SIX = [("trace at most 1436", trace_only(1436)),
       ("trace 1438, eigenvalues at most 60", bound1(1438, SQ1438, 60)),
       ("trace 1438, an eigenvalue of 60 or more", bound2(1438, 60)),
       ("binary, largest replication 9", bound1(1440, sq1440(2), 54)),
       ("binary, replication 10+, eigenvalues at most 60", bound1(1440, sq1440(6), 60)),
       ("binary, an eigenvalue of 60 or more", bound2(1440, 60))]
for name, f in SIX:
    d = f - SYLVESTER
    if not d.positive(): raise SystemExit("FAILED: " + name)
    print("proved for all s >= 0: %-48s margin at s=0: %.3g" % (name, float(d.at(0))))

# ---------- altered inputs must be refused ----------
assert roots_from_zero([-1, 0, 1]) == 1 and roots_from_zero([1, 0, 1]) == 0
assert roots_from_zero([6, -5, 1]) == 2 and roots_from_zero([0, 1, 1]) == 1 and roots_from_zero([1, -2, 1]) == 1
def shifted(eps): return SYLVESTER + Frac([eps])
altered = [("trace bound alone at trace 1438", trace_only(1438) - SYLVESTER),
           ("trace 1438 without the spread of the entries", bound1(1438, Q(1438**2, 35), 60) - SYLVESTER),
           ("equal replication treated as unequal", bound1(1440, sq1440(0), 54) - SYLVESTER),
           ("largest replication 9 with eigenvalues up to 90", bound1(1440, sq1440(2), 90) - SYLVESTER),
           ("bound (2) at 50 instead of 60", bound2(1440, 50) - SYLVESTER),
           ("comparison raised by 1/10000 (fails only for large s)", bound1(1440, sq1440(6), 60) - shifted(Q(1, 10000))),
           ("wrong comparison spectrum", bound1(1440, sq1440(2), 54) - spectrum_sum([(38, 16), (42, 10), (44, 9)]))]
for name, d in altered:
    if d.positive(): raise SystemExit("ACCEPTED (bad): " + name)
    print("refused: " + name)

# ---------- exact test on random non-binary or unequally replicated designs ----------
def test_design(blocks):
    """Exact comparison of one design with the case of the proof it falls into."""
    N = [[0] * 48 for _ in range(36)]
    for j, B in enumerate(blocks):
        for v in B: N[v][j] += 1
    r = [sum(x) for x in N]
    K = [[sum(a * b for a, b in zip(x, y)) for y in N] for x in N]
    L = [[(6 * r[i] if i == j else 0) - K[i][j] for j in range(36)] for i in range(36)]
    T = sum(L[i][i] for i in range(36)); sq = sum(x * x for row in L for x in row)
    binary = max(map(max, N)) == 1; dev = sum((x - 8)**2 for x in r)
    assert all(sum(row) == 0 for row in L) and T % 2 == 0 and (T == 1440) == binary
    if binary and dev == 0: return None
    if T <= 1436: kind, cases = "trace at most 1436", [trace_only(T)]
    elif T == 1438:
        assert sq >= SQ1438; kind, cases = "trace 1438", [bound1(T, SQ1438, 60), bound2(T, 60)]
    elif max(r) == 9:
        assert dev >= 2 and sq >= sq1440(2); kind, cases = "replication 9", [bound1(T, sq1440(2), 54)]
    else:
        assert dev >= 6 and sq >= sq1440(6); kind, cases = "replication 10+", [bound1(T, sq1440(6), 60), bound2(T, 60)]
    for s in (0, 7):
        true = trace_inverse([[L[i][j] + 1 + (s if i == j else 0) for j in range(36)] for i in range(36)]) - Q(1, 36 + s)
        assert true >= min(f.at(s) for f in cases) > SYLVESTER.at(s)
    return kind
if __name__ == "__main__":
    base = [B for R in json.load(open(os.path.join(here, "certificate.json")))["design"] for B in R]
    base = [B for R in json.load(open(os.path.join(here, "certificate.json")))["design"] for B in R]
    rng = random.Random(36); seen = {}
    for trial in range(40):
        B = [list(b) for b in base]; how = trial % 4
        if how < 2:                                      # one repeat in how + 1 different blocks
            for b in rng.sample(B, how + 1): b[:2] = [b[2], b[1]]
        else:                                            # give one variety how - 1 extra plots
            v = rng.randrange(36)
            for b in rng.sample([b for b in B if v not in b], how - 1): b[rng.randrange(6)] = v
        k = test_design(B); seen[k] = seen.get(k, 0) + 1
    assert len(seen) == 4
    print("random designs, compared exactly at s=0 and s=7:", dict(sorted(seen.items())))
    print("THEOREM E: ALL CHECKS PASSED")
