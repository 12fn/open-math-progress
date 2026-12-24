"""Common baseline lam = z^a. The population rate is z^a E_z[th]; its slope has the sign of a - z Var/E.
Random mixtures never have more than 2(n-1) turns; the explicit example reaches it; the two-group closed form (4.1) and the
uniform thresholds (4.2, 4.3) hold. Floating point: evidence, not proof.  Usage: check_common.py [SEED [CASES_PER_CELL]]"""
import sys
if not __debug__: sys.exit("do not run with -O")
import numpy as np
args = [int(x) for x in sys.argv[1:]]; assert len(args) <= 2, "usage"
seed, N = (args + [1, 400][len(args):])
rng = np.random.default_rng(seed)
s = np.linspace(-16, 34, 9000); z = np.exp(s)[:, None]
def q(th, lp, a, z=z):
    e = lp-th*z; e = e-e.max(1, keepdims=True); w = np.exp(e); w /= w.sum(1, keepdims=True)
    m = w@th; v = (w*(th-m[:, None])**2).sum(1); d = a-z[:, 0]*v/m
    assert np.isfinite(d).all() and (m > 0).all(), "a value is not a number"
    return d, m
def turns(x):
    x = x[np.abs(x) > 1e-9]; assert len(x) > 1000; return int((np.sign(x[1:]) != np.sign(x[:-1])).sum())
cells = 0
for a in (0.2, 0.5, 1.0, 2.5):
    for n in (2, 3, 4, 5, 6):
        hist = {}
        for _ in range(N):
            sp = rng.choice([1, 3, 6, 10]); lt = np.sort(rng.uniform(0, sp, n)); lt -= lt[0]
            lp = -rng.exponential(rng.choice([1, 5, 20, 60]), n)*rng.random(n)
            if rng.random() < .5: lp = lp+np.arange(n)*rng.choice([0, 1, 3, 10])
            c = turns(q(np.exp(lt), lp, a)[0]); hist[c] = hist.get(c, 0)+1
        assert max(hist) <= 2*(n-1), "Theorem B: more than 2(n-1) turns"
        assert all(c % 2 == 0 for c in hist), "odd number of turns"
        assert sum(hist.values()) == N and hist.get(2, 0) > 0, "nothing tested"
        cells += 1; print("a", a, "n", n, dict(sorted(hist.items())), flush=True)
assert cells == 20
# the example of section 3 that reaches the bound: th_i = L^i, p_i = 1
sharp = 0
for a in (0.2, 0.5, 1.0, 1.5):
    for n in (2, 3, 4, 5):
        L = 1e4; th = L**np.arange(n); ss = np.linspace(-np.log(L)*(n+.5), np.log(L)*1.5, 40000)
        c = turns(q(th, np.zeros(n), a, np.exp(ss)[:, None])[0]); assert c == 2*(n-1), "sharp example"; sharp += 1
assert sharp == 16; print("example th = L^i, p = 1: exactly 2(n-1) turns in", sharp, "cases")
# 4.1: threshold for two groups, 0.01 on either side
side = {-1: 0, 1: 0}; gomp = 0
for _ in range(3000):
    rho = np.exp(rng.uniform(.1, 4)); a = rng.choice([.3, .7, 1., 2.]); t = 1/(rho-1)
    y = (1/a+np.sqrt(1/a**2+4*t*(t+1)))/(2*t); crit = a*((t+1)/y+2*t+1+t*y)-np.log(y)
    if a == 1: assert abs(crit-(2*(rho+1)/(rho-1)-np.log(rho))) < 1e-9, "closed form for Gompertz"; gomp += 1
    sg = int(rng.choice([-1, 1])); beta = crit+sg*1e-2; z0 = beta+np.log(y)   # units th_2 - th_1 = 1
    zz = np.linspace(max(1e-6, z0-3), z0+3, 6001)[:, None]
    d = q(np.array([t, t+1]), np.array([0, beta]), a, zz)[0]; assert (d.min() < 0) == (sg > 0), "4.1 threshold"; side[sg] += 1
assert min(side.values()) > 1000 and gomp > 500
falling = 0
for _ in range(20000):
    n = rng.integers(2, 6); rho = np.exp(rng.uniform(.1, 4)); th = np.sort(np.r_[1, rho, rng.uniform(1, rho, n-2)]); lp = rng.normal(0, 6, n)
    zz = np.exp(rng.uniform(-3, 6, 200))[:, None]; d, m = q(th, lp, 1., zz); f = d < 0
    if f.any():
        assert (zz[f, 0]*(np.sqrt(rho)-1)**2 > 1).all(), "4.2 bound on z"
        assert (zz[f, 0]*m[f] > 4*rho/(rho-1)**2).all(), "4.2 bound on the rate"
        k = rho/(rho-1); assert np.log((np.exp(lp)*th)[1:].sum()/np.exp(lp[0])) > 1+k+np.log(k), "4.3 condition on shares"; falling += 1
assert falling > 5000
print("4.1 on both sides of the threshold:", side, "| 4.2 and 4.3: mixtures with a fall", falling)
print("check_common: PASSED")
