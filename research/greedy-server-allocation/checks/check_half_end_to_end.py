"""The steps of the proof of Theorem H (proof.md, sections 10.2 to 10.4), straight from the definition, exact fractions.
Shares no code with the other programs.
(1) random networks and random pairs i, j: Lemma 3, identity (10.5), m0 <= t*, the conclusion of the Pair Lemma, and the
    exchange step: 'if E n_i > 2 rho_i T and rho_j T < b/2, then moving one server from j to i is a strict gain';
(2) the probability estimate of section 10.8 again, by summing the M/M/b law itself (double precision).
This tests the steps, not the bound 1/2.  For networks where greedy is not optimal see check_half_failing_networks.py."""
import sys
import random, math
from fractions import Fraction as Q
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
random.seed(2024)
def conv(u, v): return [sum(u[k] * v[n - k] for k in range(n + 1)) for n in range(len(u))]
def f(l, c, N):
    t = [Q(1)]
    for n in range(1, N + 1): t.append(t[-1] * l / min(n, c))
    return t
def G(ls, cs, N):
    g = [Q(1)] + [Q(0)] * N
    for l, c in zip(ls, cs): g = conv(g, f(l, c, N))
    return g
def TH(ls, cs, N): g = G(ls, cs, N); return g[N - 1] / g[N]
def L(c, y):
    s = sum(y**k / math.factorial(k) for k in range(c)); w = y**c / math.factorial(c) * c / (c - y); return y + w / (s + w) * y / (c - y)
def loads(M):
    k = random.randrange(4)
    if k == 0: return [Q(random.randint(1, 40), random.randint(1, 40)) for _ in range(M)]
    if k == 1: return [Q(random.randint(1, 40))] + [Q(random.randint(30, 40))] * (M - 1)
    if k == 2: return [Q(random.randint(1, 9), 10)] * (M - 1) + [Q(random.randint(1, 60))]
    return [Q(random.choice([1, 2, 3, 5, 8, 13, 21])) for _ in range(M)]
used = gain = loss = 0
for _ in range(6000):
    M = random.randint(3, 5); N = random.randint(2, 16); ls = loads(M); cs = [random.randint(1, 4) for _ in range(M)]
    i, j = random.sample(range(M), 2); a = cs[i]; b = random.randint(1, 4); cs[j] = b + 1
    g = G(ls, cs, N); T = g[N - 1] / g[N]
    H = G([l for k, l in enumerate(ls) if k not in (i, j)], [c for k, c in enumerate(cs) if k not in (i, j)], N)
    def mean(k):
        o = G([l for q, l in enumerate(ls) if q != k], [c for q, c in enumerate(cs) if q != k], N); w = f(ls[k], cs[k], N)
        assert sum(min(n, cs[k]) * w[n] * o[N - n] for n in range(N + 1)) == ls[k] * T * g[N]
        return sum(n * w[n] * o[N - n] for n in range(N + 1)) / g[N]
    y, x = ls[i] * T, ls[j] * T; ni, nj = mean(i), mean(j)
    assert ni <= L(a, y) and nj <= L(b + 1, x), "Lemma 3"
    cs2 = list(cs); cs2[i] += 1; cs2[j] -= 1; moved = TH(ls, cs2, N)
    if not (ni > 2 * y and x < Q(b, 2)): gain += moved > T; loss += moved < T; continue
    used += 1; assert moved > T, "the exchange step"
    As = conv(f(ls[i], a + 1, N), f(ls[j], b, N)); Bs = conv(f(ls[i], a, N), f(ls[j], b + 1, N)); r = [u / v for u, v in zip(As, Bs)]
    gg = [H[N - s - 1] / H[N - s] for s in range(N)] + [Q(0)]; P = [Bs[s] * H[N - s] / g[N] for s in range(N + 1)]
    assert sum(P) == 1 and sum(p * v for p, v in zip(P, gg)) == T
    assert (moved - T) * sum(p * v for p, v in zip(P, r)) == -T * sum(p * v * (1 - w / T) for p, v, w in zip(P, r, gg)), "(10.5)"
    ts = max(s for s in range(N + 1) if gg[s] >= T); m0 = math.floor(2 * y + x); assert m0 <= ts < N, "m0 <= t* < N"
    assert r[m0 + 1] < 1 and all(r[u] <= min(r[:u]) for u in range(m0 + 1, N + 1)), "Pair Lemma"
print("(1) 6000 random networks;", used, "satisfy the hypothesis of the exchange step, and there the move is always a strict gain")
print("    the hypothesis matters: in the others the move was a gain", gain, "times and a loss", loss, "times")
assert used == 1091 and loss > 1000, (used, gain, loss)
low = 9; cases = 0
for d in range(2, 61):
    xi = (d - 1.5) / 1.25
    for b in sorted({max(d, math.ceil(78 * xi / 41)), d + 1, 2 * d + 3, 5 * d + 40}):
        if b < d or 41 * b < 78 * xi * (1 - 1e-12): continue
        p = [1.0]; cases += 1
        for m in range(1, 40 * b + 400): p.append(p[-1] * xi / min(m, b))
        tot = sum(p); below = sum(p[:d]); assert below > 1.0001 * sum((m - d) * p[m] for m in range(d, len(p)))
        low = min(low, below / tot - math.exp(-.9876 * (.9125 - .2988 * min(xi / 40, 1.591))))
assert .39 < low < .40 and cases == 180, (low, cases)
print("(2)", cases, "pairs (d, b): smallest margin of the probability %.4f" % low)
print("CHECK PASSED")
