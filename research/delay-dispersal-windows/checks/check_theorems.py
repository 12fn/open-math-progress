# Random tests of the theorems from the definition: lambda is a numerical eigenvalue of S diag(g_i(t)).  Evidence, not proof.
# usage: python3 check_theorems.py
#        python3 check_theorems.py --altered theorem1        "never more than 2 crossings" instead of 3
#                                  --altered theorem2        the condition on mortality reversed
#                                  --altered theorem4-low    the constant 8 instead of 9
#                                  --altered theorem4-high   the constant 10 instead of 9
# An altered statement must end with REJECTED and exit code 1.
import sys
if not __debug__: sys.exit('refusing to run under -O')
ALTERED = ''
if len(sys.argv) == 3 and sys.argv[1] == '--altered' and sys.argv[2] in ('theorem1', 'theorem2', 'theorem4-low', 'theorem4-high'): ALTERED = sys.argv[2]
elif len(sys.argv) > 1: print('usage: python3 check_theorems.py [--altered theorem1|theorem2|theorem4-low|theorem4-high]', file=sys.stderr); sys.exit(64)
import numpy as np, mpmath as mp
np.seterr(over='raise', invalid='raise', divide='raise')
rng = np.random.default_rng(20261223)

def need(ok, *what):
    if not ok: print('REJECTED:', *what); sys.exit(1)
def finite(x): need(np.isfinite(x).all(), 'nan or infinity'); return x
def h_of(m, c, T): return finite(np.expm1(np.maximum(np.log1p(np.outer(T, c)) - np.outer(T, m), -700)))          # g_i - 1, no cancellation
def lam1(S, m, c, T):
    """lambda - 1 = largest eigenvalue of (S - I) + S diag(g - 1)"""
    h = h_of(m, c, T); return finite(np.linalg.eigvals((S - np.eye(len(m)))[None] + S[None] * h[:, None, :]).real.max(1))
def pattern(r, tol):
    s = np.sign(finite(r)[np.abs(r) > tol]); need(len(s) > 0, 'no sign at all'); return s[np.r_[True, s[1:] != s[:-1]]]
def grid(m, c, N): return np.geomspace(1e-7 / max(1, np.max(m), np.max(c)), 60 / np.min(m), N)
def signs(S, m, c, N=1500, tol=1e-13):
    """signs of lambda - 1 on the grid; if the first one is not the sign of lambda'(0), one crossing lies before the grid (40 digits)"""
    m, c = np.asarray(m, float), np.asarray(c, float); p = list(pattern(lam1(S, m, c, grid(m, c, N)), tol))
    w = np.linalg.eig(S); pi = w[1][:, w[0].real.argmax()].real; pi /= pi.sum(); s0 = np.sign(pi @ (c - m))
    if p[0] != s0:
        mp.mp.dps = 40; t = mp.mpf(1e-7) * abs(pi @ (c - m)) * min(1, max(1 - S.max(), 1e-6)) / max(1, m.max(), c.max()) ** 2
        g = [mp.exp(-mp.mpf(a) * t) * (1 + mp.mpf(b) * t) for a, b in zip(m, c)]; n = len(m)
        col = [mp.fsum(mp.mpf(S[i, j]) for i in range(n)) for j in range(n)]
        v = max(mp.re(z) for z in mp.eig(mp.matrix([[mp.mpf(S[i, j]) / col[j] * g[j] for j in range(n)] for i in range(n)]), left=False, right=False)) - 1
        need(mp.isfinite(v) and mp.sign(v) == s0, 'lambda-1 has the wrong sign near 0', m, c); p = [s0] + p
    return p
two = lambda d: np.array([[1 - d, d], [d, 1 - d]])
def critical(m, c, T):
    """the d in [0,1] at which lambda(t) = 1, by bisection on the eigenvalue"""
    lo, hi, h = np.zeros(len(T)), np.ones(len(T)), h_of(m, c, T)
    for _ in range(45):
        d = (lo + hi) / 2; S = np.empty((len(T), 2, 2)); S[:, 0, 0] = S[:, 1, 1] = 1 - d; S[:, 0, 1] = S[:, 1, 0] = d
        up = finite(np.linalg.eigvals(S - np.eye(2) + S * h[:, None, :]).real.max(1)) > 0; lo = np.where(up, d, lo); hi = np.where(up, hi, d)
    return lo
def last_delay(m, c):
    """T*: the last time with exp(-m t)(1 + c t) = 1, or 0"""
    if c <= m: return 0.
    a = 1 / m - 1 / c; b = a + 1
    while np.log1p(c * b) > m * b: b *= 2
    for _ in range(80):
        x = (a + b) / 2
        if np.log1p(c * x) > m * x: a = x
        else: b = x
    return a

def theorem1(bound):
    H = {}
    for _ in range(4500):                             # broad draws
        m = np.exp(rng.uniform(-4, 4, 2)); c = np.exp(rng.uniform(-5, 5, 2)) * (rng.random(2) > .1)
        d = rng.choice([rng.random(), 10 ** rng.uniform(-4, 0) * .999])
        pos = c.sum() > m.sum(); p = signs(two(d), m, c); n = len(p) - 1; key = ('c1+c2 > m1+m2' if pos else 'c1+c2 < m1+m2', n); H[key] = H.get(key, 0) + 1
        need(p[-1] == -1 and n <= (bound if pos else 2) and n % 2 == pos, 'Theorem 1,', n, 'crossings at m', m, 'c', c, 'd', d)
    aimed = 0
    for _ in range(900):                              # d between a local minimum and a later maximum of the critical dispersal
        m = np.array([np.exp(rng.uniform(0, 4)), 1.]); tot = m.sum() * (1 + 10 ** rng.uniform(-3, 1)); f = rng.random(); c = tot * np.array([f, 1 - f])
        T = np.geomspace(1e-3 / tot, 60, 500); D = critical(m, c, T)
        k = [i for i in range(1, 499) if D[i] < D[i - 1] and D[i] <= D[i + 1] and D[i] > 1e-9]
        if not k or D[k[0]:].max() - D[k[0]] < 1e-6: continue
        d = D[k[0]] + rng.uniform(.1, .9) * (min(D[k[0]:].max(), 1) - D[k[0]]); n = len(signs(two(d), m, c, 4000)) - 1; aimed += 1
        need(n <= bound, 'Theorem 1,', n, 'crossings at m', m, 'c', c, 'd', d); need(n == 3, 'the set of d with two windows: ', n, 'crossings', m, c, d)
        L = [last_delay(*z) for z in zip(m, c)]; need(m[int(np.argmax(L))] < m.max(), 'Theorem 2: two windows although its condition holds', m, c)
    need(aimed > 200, 'too few aimed draws', aimed); print('Theorem 1: broad draws', H, '| aimed at two windows:', aimed, 'draws, always 3 crossings')

def delta_formula():
    k = 0
    for _ in range(300):                              # the critical dispersal delta(t) = -y1 y2/(y1+y2), y_i = 1/g_i - 1
        m, c = np.exp(rng.uniform(-2, 2, 2)), np.exp(rng.uniform(-2, 3, 2)); T = np.geomspace(1e-2 / c.max(), 20 / m.min(), 200); D = critical(m, c, T)
        y = np.expm1(np.minimum(np.outer(T, m) - np.log1p(np.outer(T, c)), 200)); s = y.sum(1); mix = (y.min(1) < 0) & (s > 0)
        F = np.where(s > 0, 0., 1.); F[mix] = np.minimum(1, -y[mix, 0] * y[mix, 1] / s[mix]); need(np.abs(D - F).max() < 1e-7, 'delta(t)', m, c); k += mix.sum()
    need(k > 1000, 'too few times'); print('critical dispersal: formula agrees with bisection at', k, 'times')

def theorem2(reverse):
    cnt = 0
    for _ in range(4000):                             # if the condition holds, the critical dispersal does not increase with t: one crossing for every d
        m = np.exp(rng.uniform(-2, 2, 2)) if rng.random() < .7 else np.ones(2)
        tot = m.sum() * (1 + rng.choice([0, 10 ** rng.uniform(-4, 1)])); f = rng.random(); c = tot * np.array([f, 1 - f])
        L = [last_delay(*z) for z in zip(m, c)]; i = int(np.argmax(L))
        if L[i] == 0 or (m[i] >= m[1 - i] if reverse else m[i] < m[1 - i]): continue
        T = np.r_[1e-7 / tot, np.geomspace(1e-3 / tot, L[i] * 1.1, 200)]; D = critical(m, c, T); cnt += 1
        need(np.all(np.diff(D[1:]) <= 1e-9) and (D[0] > 1 - 1e-9 or tot < m.sum() * (1 + 1e-5)), 'Theorem 2 with', 'the reversed' if reverse else 'its', 'condition: a second window for some d at m', m, 'c', c)
    need(cnt > 1000, 'too few draws'); print('Theorem 2:', cnt, 'draws, one crossing for every d')

def proposition1():
    for _ in range(1000):
        c = np.exp(rng.uniform(-3, 3, 2)); r = np.log1p(np.maximum(lam1(two(rng.random()), np.ones(2), c, np.linspace(1e-7, 12, 3000)), -1 + 1e-300)); s = pattern(np.diff(r), 1e-10)
        need(np.sum((s[:-1] > 0) & (s[1:] < 0)) <= 1 and (c.sum() <= 2 or len(s) <= 2), 'Proposition 1', c)
    print('Proposition 1: 1000 draws, at most one local maximum of ln(lambda)')

def pool(pi, d): return (1 - d) * np.eye(len(pi)) + d * np.outer(pi, np.ones(len(pi)))
def theorem4_random():
    cnt = 0
    for _ in range(4500):
        n = rng.integers(2, 8); pi = rng.dirichlet(np.ones(n) * rng.choice([.5, 2, 20]))
        if pi.min() < 1e-4: continue
        p = pi.min(); k = 9 * (1 - 2 * p) ** 2 / (32 * p * (1 - p)); ds = k / (1 + k); d = ds + (1 - ds) * rng.choice([1e-3, rng.random()])
        x = rng.dirichlet(np.ones(n) * .5) / pi if rng.random() < .5 else np.where(np.arange(n) == pi.argmin(), 1 + rng.exponential(5), 1.)
        c = x / (x @ pi) * (1 + 10 ** rng.uniform(-5, 0)); need(signs(pool(pi, d), np.ones(n), c, tol=1e-14) == [1, -1], 'Theorem 4 above the threshold', pi, d, c); cnt += 1
    for _ in range(800):                              # d > 1, allowed while S >= 0
        n = rng.integers(2, 6); pi = rng.dirichlet(np.ones(n) * 20); S = pool(pi, rng.uniform(1, 1 / (1 - pi.min()))); need(S.min() > -1e-12, 'S < 0')
        x = rng.dirichlet(np.ones(n) * .5) / pi; c = x / (x @ pi) * (1 + 10 ** rng.uniform(-5, 0)); need(signs(S, np.ones(n), c, tol=1e-14) == [1, -1], 'Theorem 4, d > 1', pi, c); cnt += 1
    print('Theorem 4: ', cnt, 'random draws above the threshold, one crossing each')

def log_lambda(S, c, t):                              # 50 digits; S G is similar to a symmetric matrix
    n = len(c); g = [(1 + x * t) * mp.exp(-t) for x in c]; w = [mp.sqrt(S[i, 0 if i else 1]) for i in range(n)]
    A = mp.matrix(n, n)
    for i in range(n):
        for j in range(n): A[i, j] = S[i, j] * g[j] * (w[j] / w[i]) * mp.sqrt(g[i] / g[j])
    need(max(abs(A[i, j] - A[j, i]) for i in range(n) for j in range(n)) < mp.mpf('1e-45'), 'not symmetric')
    v = mp.log(max(mp.eigsy(A, eigvals_only=True))); need(mp.isfinite(v), 'nan'); return v
def upward(pi, eta_inverse):
    """the example of the converse proof: one rich patch at the smallest weight.  Looks for a time at which lambda passes 1 upwards"""
    n = len(pi); p = min(pi); i0 = pi.index(p); d = eta_inverse / (1 + eta_inverse)
    S = mp.matrix([[(1 - d if i == j else 0) + d * pi[i] for j in range(n)] for i in range(n)])
    for t in [mp.mpf(2) ** -j for j in range(2, 23)]:
        extra = t ** 3 * mp.mpf('1e-4'); c_of = lambda b: [1 + extra + (b if i == i0 else -b * p / (1 - p)) for i in range(n)]
        lo, hi = mp.mpf(0), (1 - p) / p
        if log_lambda(S, c_of(hi), t) < 0: continue
        for _ in range(90):
            b = (lo + hi) / 2
            if log_lambda(S, c_of(b), t) < 0: lo = b
            else: hi = b
        c = c_of(hi)
        if log_lambda(S, c, t * mp.mpf('1.02')) > 0 and log_lambda(S, c, t * mp.mpf('0.98')) < 0:
            need(min(c) >= 0 and mp.fsum(x * y for x, y in zip(pi, c)) > 1 and log_lambda(S, c, t * mp.mpf('1e-7')) > 0, 'the example is not admissible'); return t
    return None
def theorem4_sharp(C):
    """claims the threshold d/(1-d) = C (1-2p)^2/(32 p(1-p)): a second window just below it, none just above it"""
    mp.mp.dps = 50; laws = [['1/3'] * 3, ['1/4'] * 4, ['1/10'] * 10, ['1/3', '2/3'], ['9/20', '11/20'], ['1/5', '3/10', '1/2']]
    for law in laws:
        pi = [mp.mpf(a) / mp.mpf(b) for a, b in (x.split('/') for x in law)]; p = min(pi); k = C * (1 - 2 * p) ** 2 / (32 * p * (1 - p)); found = []
        for f in ('1.001', '1.01'): need(upward(pi, k * mp.mpf(f)) is None, 'Theorem 4 with the constant', C, ': a second window at', f, 'times the claimed threshold, weights', ' '.join(law))
        for f in ('0.5', '0.9', '0.97', '0.999'):
            t = upward(pi, k * mp.mpf(f)); need(t is not None, 'Theorem 4 with the constant', C, ': no second window at', f, 'times the claimed threshold, weights', ' '.join(law)); found.append(mp.nstr(t, 3))
        print('Theorem 4, weights', ' '.join(law), ': second window at .5, .9, .97, .999 of the threshold (upward crossing at t =', ', '.join(found) + '), none at 1.001 and 1.01')

if ALTERED == 'theorem1': theorem1(2)
elif ALTERED == 'theorem2': theorem2(True)
elif ALTERED == 'theorem4-low': theorem4_sharp(8)
elif ALTERED == 'theorem4-high': theorem4_sharp(10)
else: theorem1(3); delta_formula(); theorem2(False); proposition1(); theorem4_random(); theorem4_sharp(9)
print('ALL OK')
