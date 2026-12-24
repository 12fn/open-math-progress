# Which number decides?  r = ln(lambda), with lambda the dominant eigenvalue of matrix (20) of the source, against formula (19) as printed there,
# y ln(g1) + (1-y) ln(g2), where y is the share of patch 1 in the dominant eigenvector.
#   part 1  the table in README.md, 40 digits, asserted; also  y g1 + (1-y) g2 = lambda
#   part 2  the two-patch examples with symmetric S under formula (19)
#   part 3  one example with two windows under BOTH numbers, in interval arithmetic (mpmath.iv), so its signs are rigorous
#   part 4  random cases with mean c > mean m: how often each number changes sign (evidence, no theorem)
# usage: python3 check_formula19.py
import sys
if not __debug__: sys.exit('refusing to run under -O')
if sys.argv[1:]: print('usage: python3 check_formula19.py', file=sys.stderr); sys.exit(64)
import numpy as np, mpmath as mp

mp.mp.dps = 40
SHOWN = [('0.00392', '0.00392'), ('-0.00365', '-0.00397'), ('0.0151', '0.0053'), ('-3.81', '-5.46')]     # as in README.md
def both(m, c, d, t):
    m, c, d, t = [mp.mpf(x) for x in m], [mp.mpf(x) for x in c], mp.mpf(d), mp.mpf(t)
    g = [mp.exp(-a * t) * (1 + b * t) for a, b in zip(m, c)]
    E, V = mp.eig(mp.matrix([[(1 - d) * g[0], d * g[1]], [d * g[0], (1 - d) * g[1]]]))
    k = max((0, 1), key=lambda i: mp.re(E[i])); y = mp.re(V[0, k] / (V[0, k] + V[1, k])); lam = mp.re(E[k])
    assert 0 < y < 1 and abs((y * g[0] + (1 - y) * g[1]) / lam - 1) < mp.mpf('1e-30')
    return mp.log(lam), y * mp.log(g[0]) + (1 - y) * mp.log(g[1])
print('d=0.3, m=(10,0.01), c=(50,0.1)')
for t, a, b in [('0.05', '0.520', '0.458'), ('2', '-0.194', '-4.50'), ('50', '0.935', '-146.7'), ('2000', '-15.05', '-6007')]:
    x, z = both(('10', '0.01'), ('50', '0.1'), '0.3', t)
    for got, say in ((x, a), (z, b)):
        assert abs(got - mp.mpf(say)) <= mp.mpf(10) ** -len(say.partition('.')[2]) * mp.mpf('0.5001'), (t, got, say)
    print('  t = %-5s ln(lambda) = %-12s formula (19) = %s' % (t, mp.nstr(x, 6), mp.nstr(z, 6)))

def curves(m, c, d, T):
    """ln(lambda) and formula (19) on the times T; patch 1 is the one with the larger g at each time"""
    q = 1 - d; L = np.log1p(np.outer(T, c)) - np.outer(T, m); hi, lo = L.max(1), L.min(1); rho = np.exp(lo - hi)
    disc = np.sqrt((q * (1 - rho)) ** 2 + 4 * d * d * rho); k = (disc + q * (1 - rho)) / (2 * d); y = k / (1 + k)
    # lambda - 1 without cancellation: largest eigenvalue of S diag(g) - I = (S - I) + S diag(g - 1)
    h1, h2 = np.expm1(hi), np.expm1(lo); a, b = -d + q * h1, -d + q * h2
    s = np.sqrt((a - b) ** 2 / 4 + d * d * (1 + h1) * (1 + h2)); lam1 = np.maximum((a + b) / 2 + s, -1)
    f = y * hi + (1 - y) * lo; assert np.isfinite(lam1).all() and np.isfinite(f).all()
    return lam1, f
def changes(v, tol=1e-14):
    s = np.sign(v[np.abs(v) > tol]); return int(np.sum(s[1:] != s[:-1])), s[0], s[-1]
def grid(m, c, N): return np.geomspace(1e-7 / max(m.max(), c.max(), 1), 80 / m.min(), N)

for m, c, d in [((10, .01), (50, .1), .3), ((5, 1), (0, 6.475), .6458), ((5, 1), (3.0916, 3.0916), .38784), ((2, 1), (1.50128, 1.50128), .105776),
                ((1.5, 1), (1.25012667, 1.25012667), .039275), ((10, 1), (6.9216, 6.9216), .64707)]:
    m, c = np.array(m, float), np.array(c, float); a, b = curves(m, c, d, grid(m, c, 40000)); na, nb = changes(a), changes(b)
    assert na == (3, 1, -1) and nb == (1, 1, -1), (m, c, d, na, nb)
print('six two-patch examples with symmetric S: ln(lambda) changes sign 3 times, formula (19) once')

iv = mp.iv; iv.dps = 60
signs = ['', '']; shown = []
for t in ('0.006', '0.025', '0.12', '6'):
    m, c, d, x = [iv.mpf(20), iv.mpf(1)], [iv.mpf('22.3'), iv.mpf('1.35')], iv.mpf('0.015'), iv.mpf(t); q = 1 - d
    g = [iv.exp(-u * x) * (1 + v * x) for u, v in zip(m, c)]
    lam = (q * (g[0] + g[1]) + iv.sqrt((q * (g[0] - g[1])) ** 2 + 4 * d * d * g[0] * g[1])) / 2        # larger root of the characteristic polynomial
    y = d * g[1] / (lam - q * g[0] + d * g[1])                                                         # first row of S G (y,1-y) = lambda (y,1-y)
    two = (iv.log(lam), y * iv.log(g[0]) + (1 - y) * iv.log(g[1]))
    for k, v in enumerate(two):
        assert v.b - v.a < mp.mpf('1e-40') and (v.a > 0 or v.b < 0), 'undecided'; signs[k] += '+' if v.a > 0 else '-'
    shown.append(tuple(mp.nstr(mp.mpf(v.mid), 3) for v in two))
assert signs == ['+-+-', '+-+-'], signs
assert shown == SHOWN, shown
print('d=0.015, m=(20,1), c=(22.3,1.35), t = 0.006, 0.025, 0.12, 6: both numbers have the signs +-+- (interval arithmetic)')
print('  ln(lambda), formula (19):', shown)

rng = np.random.default_rng(20261223); H = [{}, {}]; draws = 0
while draws < 6000:
    m = np.exp(rng.uniform(-3, 3, 2)); aimed = draws >= 3000
    if aimed: c = m.sum() * (1 + 10 ** rng.uniform(-3, 1)) * np.array([1, 0]); f = rng.random(); c = c[0] * np.array([f, 1 - f])
    else: c = np.exp(rng.uniform(-4, 5, 2))
    if c.sum() <= m.sum() * (1 + 1e-6): continue
    draws += 1; T = grid(m, c, 3000); d = rng.random()
    if aimed:                                 # a dispersal value for which ln(lambda) may well change sign three times
        L = np.log1p(np.outer(T, c)) - np.outer(T, m); u = np.expm1(np.minimum(-L, 300)); mixed = (u.min(1) < 0) & (u.sum(1) > 0)
        D = np.where(u.sum(1) > 0, 0., 9.); D[mixed] = -u[mixed, 0] * u[mixed, 1] / u[mixed].sum(1)
        k = [i for i in range(1, len(T) - 1) if D[i] < D[i - 1] and D[i] <= D[i + 1] and 1e-6 < D[i] < 1]
        if k: top = min(1, D[k[0]:].max()); d = D[k[0]] + rng.uniform(.05, .95) * (top - D[k[0]])
        if not 1e-6 < d < 1: d = rng.random()
    a, b = curves(m, c, d, T); na, nb = changes(a), changes(b)
    assert na[0] in (0, 1, 2, 3) and na[2] == -1 and nb[2] == -1, (m, c, d, na, nb)
    key = (na[0], nb[0]); H[aimed][key] = H[aimed].get(key, 0) + 1
for name, h in zip(('3000 broad cases', '3000 aimed cases'), H):
    print(name + ', {(sign changes of ln(lambda), of formula (19)): count} =', dict(sorted(h.items())))
assert set(H[0]) <= {(1, 1), (3, 1)} and set(H[1]) == {(1, 1), (3, 1), (3, 3)}, H
print('ALL OK')
