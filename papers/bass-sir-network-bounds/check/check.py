"""Tests for the paper. They are tests, not proofs. Prints rounded values only, so that the output is reproducible."""
import itertools, math, random, sys
from fractions import Fraction as Fr
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from model import *

random.seed(1); rng = np.random.default_rng(1)
failed = 0


def test(name, ok):
    global failed
    failed += not ok
    print(('ok      ' if ok else 'FAILED  ') + name)


def planted(name, noticed):
    global failed
    failed += not noticed
    print(('caught  ' if noticed else 'MISSED  ') + 'planted error: ' + name)


def random_network(M, q):
    w = rng.random((M, M))*(rng.random((M, M)) < .7); np.fill_diagonal(w, 0)
    for j in range(M):
        if w[:, j].sum() == 0: w[(j+1) % M, j] = 1
        w[:, j] *= q/w[:, j].sum()
    return w


def integral(y, length):
    """Simpson's rule for values on an even number of equal steps."""
    return length/(len(y)-1)/3*(y[0] + y[-1] + 4*y[1:-1:2].sum() + 2*y[2:-1:2].sum())


# ---------- 1. the expansion for short times (Theorem 1), exact ----------
def c_values(w, q, echo=True):
    M = range(len(w))
    return [sum(w[k][j]**2 + (w[k][j]*w[j][k] if echo else 0) for k in M)/q**2 for j in M]


def expansion(w, p, q, r, echo=True):
    # S''' = p^2 q - p^3 + 2 p^2 q - p q^2 + p q (r + p) + p q^2 c
    base = p**2*q - p**3 + 2*p**2*q - p*q**2 + p*q*(r+p)
    return [[Fr(1), -p, p*p - p*q, base + p*q*q*c] for c in c_values(w, q, echo)]


ok, wrong = True, False
for trial in range(30):
    M = random.choice([2, 3, 4]); p, q, r = (Fr(random.randint(1, 9), random.randint(1, 9)) for _ in range(3))
    if trial % 5 == 0: r = Fr(0)
    w = [[Fr(0)]*M for _ in range(M)]
    for j in range(M):
        v = [0 if k == j else random.randint(0, 3) for k in range(M)]
        if not sum(v): v[(j+1) % M] = 1
        for k in range(M): w[k][j] = q*Fr(v[k], sum(v))
    d = list(zip(*derivatives(w, p, r)))
    ok &= all(list(x) == y for x, y in zip(d, expansion(w, p, q, r)))
    wrong |= any(list(x) != y for x, y in zip(d, expansion(w, p, q, r, echo=False)))
test('derivatives of order 0 to 3 at t = 0 agree with the proof of Theorem 1 for 30 random networks (exact)', ok)
planted('Theorem 1 without the echo term', wrong)

p, q, r = Fr(1, 3), Fr(2), Fr(5, 7)
C = derivatives(equal_weights(6, comb_edges(3), q), p, r); L = derivatives(one_sided_ring(4, q), p, r)
test('comb with 6 nodes against the one-sided ring: S has the same derivatives up to order 2, the third differs by '
     'p q^2/9 (exact)', all(sum(C[i])/6 == sum(L[i])/4 for i in range(3)) and sum(C[3])/6 - sum(L[3])/4 == p*q*q/9)

# remainder: at most 3 p L^3 t^4 for t <= 1/L, L = p+q+r
worst = 0
for _ in range(20):
    M = int(rng.integers(2, 6)); p, q, r = rng.uniform(.05, 2, 3); w = random_network(M, q); L = p+q+r
    ts = np.linspace(0, 1/L, 6); f = levels(w, p, r, ts, 30)
    base = [float(x) for x in expansion([[0.]*M]*M, p, q, r)[0]]
    c = np.array(c_values(w, q))
    for t, v in zip(ts[1:], f[1:]):
        poly = -(base[1]*t + base[2]*t*t/2 + (base[3] + p*q*q*c)*t**3/6)
        worst = max(worst, (np.abs(v-poly)/(3*p*L**3*t**4)).max())
test('remainder for 20 random networks: at most 3 p L^3 t^4 for t <= 1/L', worst <= 1)

# ---------- 2. the bounds at every node ----------
lo = hi = gap = 9; low_line = up_unequal = 9
for trial in range(60):
    M = int(rng.integers(2, 6)); p, r = 10**rng.uniform(-2, .3), 10**rng.uniform(-2, .5); q = 1.
    if trial % 2: w = random_network(M, q)
    else:
        while True:
            E = [e for e in itertools.combinations(range(M), 2) if rng.random() < .6]
            if {a for e in E for a in e} == set(range(M)): break
        w = np.array(equal_weights(M, E, q))
    ts = np.array([0, .1, .5, 1, 2, 4, 8]); f = levels(w, p, r, ts, 80)[1:]; t = ts[1:]
    low, up = pair(p, q, r, t), nonspatial(p, q, r, ts)[1:]
    lo = min(lo, (f - low[:, None]).min()); hi = min(hi, (up[:, None] - f).min())
    m = np.array([integral((1-np.exp(-p*(x-u)))*np.exp(-r*u), x) for x in t for u in [np.linspace(0, x, 401)]])
    eps = np.outer(np.exp(-2*(p+q)*t)*m**2/2, w.max(0)**2)
    gap = min(gap, (up[:, None] - f - .999*eps).min())
    low_line = min(low_line, (f - line(p, q, r, ts)[1:, None]).min())
test('60 random networks, all nodes, 6 times: f_pair <= f_j <= f_nonspatial (up to 1e-7)', lo > -1e-7 and hi > -1e-7)
test('the same networks: the explicit gap of Section 6 below f_nonspatial', gap > -1e-7)
planted('the line as a lower bound for every node', low_line < -1e-3)
p, q, r = .3, 1., .5; ts = np.linspace(0, 6, 7)
f = levels([[0, q], [q, 0]], p, r, ts)
test('two nodes that influence each other: equality with f_pair (up to 1e-7)', np.abs(f - pair(p, q, r, ts)[:, None]).max() < 1e-7)
w = np.zeros((4, 4)); w[1:, 0] = 2*q/3; w[0, 1:] = 2*q/3  # sums 2q and 2q/3 with mean q
f = levels(w, p, r, np.array([0, .3]))[:, 0]
planted('the upper bound at every node if only the mean of the sums is q', f[1] > nonspatial(p, q, r, np.array([0, .3]))[1] + 1e-5)

# ---------- 3. connected networks close to the pair ----------
ok = below = True
for eps in (.03, .003):
    w = np.zeros((6, 6))
    for i in range(6): w[i, i ^ 1] = q-eps; j = (i+1) % 6 if i % 2 else (i-1) % 6; w[i, j] = eps
    assert np.allclose(w, w.T) and np.allclose(w.sum(0), q)
    f = levels(w, p, r, ts, 40); g = pair(p, q, r, ts)[:, None]
    ok &= bool((f[1:] > g[1:]).all() and (f <= g + 2*eps*ts[:, None] + 1e-7).all())
    if eps < .01: below = bool((f[1:5] < line(p, q, r, ts)[1:5, None]).all())
test('ring with weights q-e, e in turn, 6 nodes: f_pair < f_j <= f_pair + 2et; for e = 0.003 below the line for t = 1, 2, 3, 4', ok and below)

# ---------- 4. the comb ----------
ok = True
for p, q, r in ((1., 1., 0.), (1., 1., .5), (.3, 1., 2.), (.2, 3., .1)):
    L = p+q+r; t1 = q*q/(324*L**3); ts = np.array([0, t1/2, t1])
    ok &= bool((comb(p, q, r, ts) - line(p, q, r, ts))[1:].max() < 0)
    ts = np.array([0, .3, .6])/L
    ok &= bool(np.abs(levels(equal_weights(8, comb_edges(4), q), p, r, ts, 12).mean(1) - comb(p, q, r, ts)).max() < 1e-4)
test('comb below the line up to t = q^2/(324 L^3); finite comb with 8 nodes close to the equations for the infinite one', ok)


def chi_comb(x):
    a, b = x/(3+x), x/(1+x); s = (1+a)/(1-a)
    return ((1+b)*s + 1 + a*((1+b)*s - b))/2


pts = [Fr(i, 7) for i in range(1, 15)]
test('mean outbreak size of the comb, formula of Section 4 at 14 rational points (exact; numerator degree at most 4)',
     all(chi_comb(x) == 1 + x - x*x*(1-x)/(3*(1+x)*(3+x)) for x in pts))
planted('comb and line have the same mean outbreak size', any(chi_comb(x) != 1+x for x in pts))
print('        outbreak sizes for q/r = 1/2: line 3/2, comb', chi_comb(Fr(1, 2)))


def G(q, r, t, n=4000):
    """int_0^t int_0^s d(v) dv ds = int_0^t (t-v) d(v) dv with d(v) = (q/3) e^{-rv} (2 e^{-qv/3} - 1 - e^{-qv})."""
    v = np.linspace(0, t, n+1); d = q/3*np.exp(-r*v)*(2*np.exp(-q*v/3) - 1 - np.exp(-q*v))
    return integral((t-v)*d, t)


ok = True; ts = np.array([0, 1, 3, 10, 30.])
for q, r in ((1., 2.), (1., 1.), (1., .5)):
    p = 1e-6; D = (line(p, q, r, ts, 2000) - comb(p, q, r, ts, 2000))/p; g = np.array([G(q, r, t) for t in ts])
    ok &= bool(np.abs(D-g).max() < 5e-2*max(1, np.abs(g).max()) and np.abs(D[1]-g[1]) < 1e-4)
    if q <= r: ok &= bool((g[1:] > 0).all() and (D[1:] > 0).all())
    else: planted('Theorem 3 also for q = 2r', g[-1] < 0 and D[-1] < 0)
test('(f_line - f_comb)/p for p = 1e-6 agrees with the function G in the proof of Theorem 3; positive for q <= r', ok)

# ---------- 5. the least short-time value among connected graphs ----------


def excess(M, E):
    """sum over the edges of x(x - 5/4), x = 1/deg + 1/deg, which is the sum of c_j minus 5M/4."""
    deg = [0]*M
    for a, b in E: deg[a] += 1; deg[b] += 1
    return sum((Fr(1, deg[a]) + Fr(1, deg[b]))*(Fr(1, deg[a]) + Fr(1, deg[b]) - Fr(5, 4)) for a, b in E)


def all_connected(M):
    """Largest excess over all connected labelled graphs with M nodes; integer arithmetic (unit 1/(4*420^2))."""
    E = list(itertools.combinations(range(M), 2)); best = None
    inc = np.array([[v in e for e in E] for v in range(M)])
    inv = np.array([0] + [420//k for k in range(1, 8)], dtype=np.int64)
    for start in range(0, 2**len(E), 2**17):
        m = np.arange(start, min(start + 2**17, 2**len(E)))
        x = (m[:, None] >> np.arange(len(E))) & 1
        deg = x @ inc.T.astype(np.int64)
        keep = (deg > 0).all(1) & (x.sum(1) >= M-1); x, deg = x[keep], deg[keep]
        if not len(x): continue
        reach = np.zeros((len(x), M), bool); reach[:, 0] = True
        for _ in range(M-1):
            for i, (a, b) in enumerate(E):
                t = (x[:, i] == 1) & (reach[:, a] | reach[:, b]); reach[:, a] |= t; reach[:, b] |= t
            if reach.all(): break
        ok = reach.all(1); x, deg = x[ok], deg[ok]
        if not len(x): continue
        y = inv[deg]; s = np.zeros(len(x), dtype=np.int64)
        for i, (a, b) in enumerate(E):
            z = y[:, a] + y[:, b]; s += x[:, i]*z*(4*z - 5*420)
        best = s.max() if best is None else max(best, s.max())
    return Fr(int(best), 4*420**2)


def tree(code):
    M = len(code)+2; deg = [1 + code.count(v) for v in range(M)]; E = []
    for v in code:
        u = next(i for i in range(M) if deg[i] == 1); E.append((u, v)); deg[u] -= 1; deg[v] -= 1
    E.append(tuple(i for i in range(M) if deg[i] == 1)); return E


got = [all_connected(M) for M in range(3, 8)]
print('        largest value of sum(c_j) - 5M/4 over all connected graphs, M = 3, ..., 7:', *got)
test('these values are at most 3/4', max(got) == Fr(3, 4))
planted('the bound 5/4 for the mean of c_j also for M = 7', got[-1] > 0)
ok, cycles = True, 0
for M in range(2, 7):
    P = list(itertools.combinations(range(M), 2))
    for E in itertools.chain(itertools.combinations(P, M-1), itertools.combinations(P, M)):
        seen = {0}
        for _ in range(M): seen |= {v for e in E if seen & set(e) for v in e}
        if len(seen) < M: continue
        v = excess(M, E) + Fr(M, 4); deg = [sum(x in e for e in E) for x in range(M)]  # M(C-1)
        if len(E) == M and set(deg) == {2}: ok &= v == 0; cycles += 1
        else: ok &= v > 0
test('all trees and connected graphs with one cycle, 2 to 6 nodes: C > 1, except C = 1 for the %d labelled cycles' % cycles, ok)
planted('C > 1 also for connected graphs with M+1 edges', excess(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]) + 1 <= 0)
best = -9
for M in (8, 9, 10, 12, 16):
    for _ in range(1500):
        n = random.choice([2, 3, M]); E = tree([random.randrange(n) if random.random() < .7 else random.randrange(M) for _ in range(M-2)])
        if random.random() < .3:
            S = {tuple(sorted(e)) for e in E} | {tuple(sorted(random.sample(range(M), 2))) for _ in range(random.randint(1, 4))}; E = sorted(S)
        best = max(best, excess(M, E))
test('7500 random connected graphs with 8 to 16 nodes: the mean of c_j is at most 5/4', best <= 0)
ok = all(excess(2*n+1, [(0, 2*i+1) for i in range(n)] + [(2*i+1, 2*i+2) for i in range(n)]) == -Fr(1, 4) + Fr(1, n) for n in range(1, 40))
test('spider with n arms: sum(c_j) - 5M/4 = 1/n - 1/4 (exact)', ok)

# ---------- 6. the numbers in the text ----------
p, q, r = .02, 1., .5; ts = np.array([0, 1, 2, 5, 10, 20.])
print('Adoption levels in percent for p = 0.02, q = 1, r = 0.5')
print('t             ', *('%7d' % t for t in ts[1:]))
for name, v in (('pair', pair(p, q, r, ts)), ('spider, limit', spider(p, q, r, ts)), ('comb', comb(p, q, r, ts)),
                ('one-sided line', line(p, q, r, ts)), ('nonspatial', nonspatial(p, q, r, ts))):
    print('%-14s' % name, *('%7.2f' % (100*x) for x in v[1:]))
p, q = .1, 1.; ts = np.arange(0, 12.01, .05)
E = attachment_edges(4000, 1, np.random.default_rng(11))
print('p/q = 0.1; half-life of line, comb, attachment tree with 4000 nodes; largest deficit of comb and tree against the line')
for r in (0., .1, 1.):
    l, c, a = line(p, q, r, ts, 8), comb(p, q, r, ts, 8), on_tree(4000, E, p, q, r, ts, 1)
    print('r/q = %-4g' % r, *('%6.3f' % np.interp(.5, f, ts) for f in (l, c, a)), ' %.4f %.4f' % ((l-c).max(), (l-a).max()))
ts = np.linspace(0, 60, 241); d = comb(.001, 1., 0., ts, 20) - line(.001, 1., 0., ts, 20)
print('p/q = 0.001, r = 0: largest lead of the comb over the line %.3f at qt = %.0f' % (d.max(), ts[d.argmax()]))
ts = np.array([0, .5, 1, 2])
E3 = [(0, 1), (1, 2), (1, 3), (3, 4)]
test('tree equations agree with the full chain for a tree with 5 nodes', np.abs(on_tree(5, E3, .2, 1., .4, ts, 40) - levels(equal_weights(5, E3, 1.), .2, .4, ts).mean(1)).max() < 1e-7)
val = []
for m in (1, 2, 3, 4):
    E = np.array(attachment_edges(30000, m, np.random.default_rng(m))); y = 1/np.bincount(E.ravel())
    val.append(((y[E[:, 0]] + y[E[:, 1]])**2).sum()/30000)
print('C for preferential attachment, 30000 nodes, m = 1, 2, 3, 4:', *('%.3f' % v for v in val))
test('these values are above 1/m by at least 0.03', all(v > 1/m + .03 for m, v in zip((1, 2, 3, 4), val)))
print('ALL TESTS PASS' if not failed else '%d TESTS FAILED' % failed)
sys.exit(failed > 0)
