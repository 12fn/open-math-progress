"""Different paces (proof.md section 5): (i) sympy, the identities; (ii) the formula for the slope that the search uses, against
differences of the rate itself; (iii) the final inequalities on random points; (iv) seeded random search, two groups: never more
than 4 turns, three groups: how many are found. (ii)-(iv) are floating point: evidence, not proof.
Usage: check_slopes.py [SEED [CASES_FOR_2_GROUPS [CASES_FOR_3_GROUPS]]]"""
import sys
if not __debug__: sys.exit("do not run with -O")
import numpy as np, sympy as sp
from mpmath import mp, mpf, exp as mexp
args = [int(x) for x in sys.argv[1:]]; assert len(args) <= 3, "usage"
seed, N2, N3 = args+[1, 4000, 8000][len(args):]
rng = np.random.default_rng(seed)
# (i) identities
t, a1, a2, b1, b2, be = sp.symbols('t a1 a2 b1 b2 beta', positive=True)
h1 = a1*sp.exp(b1*t); h2 = a2*sp.exp(b2*t); L = be+h1/b1-h2/b2; D = h1-h2
Z = lambda e: sp.simplify(sp.expand(sp.powsimp(sp.expand(e)))) == 0
assert Z(sp.diff(L, t)-D), "L' = d"
d1 = sp.diff(D, t); d2 = sp.diff(D, t, 2)
assert Z(d1**2-D*d2-(b2-b1)**2*h1*h2), "d'^2 - d d''"
for bi, hi in ((b1, h1), (b2, h2)):
    Ti = bi*hi/D**2; e = sp.diff(sp.log(Ti), t)/D; eL = sp.diff(e, t)/D
    assert sp.simplify(e-(bi-2*d1/D)/D) == 0, "e_i"
    assert sp.simplify(sp.expand(sp.simplify((eL*D**4)-(4*d1**2-2*D*d2-bi*D*d1)))) == 0, "E_i"
S1 = sp.exp(-h1/b1); S2 = sp.exp(be-h2/b2); S = S1+S2; mu = (h1*S1+h2*S2)/S; y = S2/S1
F = b1*h1*(1+1/y)+b2*h2*(1+y)-D**2
vals = {a1: sp.Rational(3, 7), a2: sp.Rational(1, 5), b1: sp.Rational(2, 3), b2: sp.Rational(9, 5), be: sp.Rational(1, 3)}
for tt in (-1, 0, sp.Rational(1, 2), 2):
    assert abs(sp.N((sp.diff(mu, t)-S1*S2/S**2*F).subs(vals).subs(t, tt), 40)) < 1e-30, "formula for mu'"
m, R, H = sp.symbols('m R H', positive=True); q = 1-R; p = 1-m*R; s = 1-m**2*R; v = m*R; dl = m-1
E1 = 4*p**2-2*q*s-p*q; E2 = 4*p**2-2*q*s-m*p*q; A1 = (q-2*p)**2+E1; A2 = (m*q-2*p)**2+E2
for name, e in (("E1", E1-(2*p**2+2*dl**2*R-p*q)), ("E2", E2-(2*p**2+2*dl**2*R-m*p*q)),
                ("E1 as a quadratic", E1-(q**2-3*q*dl*R+2*dl**2*R**2+2*dl**2*R)), ("E2 as a quadratic", E2-(q**2-dl*q*(1+2*R)+dl**2*R*(3+R))),
                ("discriminant of E2", (q*(1+2*R))**2-4*q**2*R*(3+R)-q**2*(1-8*R)), ("E2 at m = 2", E2.subs(m, 2)-4*R**2),
                ("A1", A1-((q-2*p)*(q-3*p)+2*dl**2*R)), ("A2", A2-((m*q-2*p)*(m*q-3*p)+2*dl**2*R))):
    assert sp.expand(e) == 0, name
# (iii) inequalities
f = lambda e: sp.lambdify((m, R, H), e, 'numpy'); n0 = 1000000
R_ = rng.uniform(0, 1, n0)**rng.choice([1, 3, 8], n0)
M = rng.uniform(1, 2, n0); assert f(E1)(M, R_, 0).min() > -1e-12 and f(E2)(M, R_, 0).min() > -1e-12, "5.2, 5.3: E1, E2 for m <= 2"
M = 2+rng.exponential(3, n0)*rng.random(n0)
assert f(E1)(M, R_, 0).min() > -1e-12 and (f(A1+v*A2)(M, R_, 0)/(1+M**4)).min() > -1e-12, "5.4: E1, A1 + v A2"
Hq = (1+np.sqrt(M*R_))**2*(1+rng.exponential(1, n0)*rng.integers(0, 2, n0))
assert ((Hq+(M*(1-R_)-2*(1-M*R_)))**2+f(E2)(M, R_, 0)).min() > 0, "5.4: B2"
low = f(E2)(2.5, np.linspace(0, 1, 1001), 0).min(); assert low < -.01, "E2 should go negative for m > 2"
print("identities and inequalities hold; E2 alone does go negative for m = 2.5:", round(float(low), 4))
# slope of the rate has the sign of 1 - Var(h)/sum w_i b_i h_i
def slope(a, b, lp, x):
    lh = np.log(a)+b*x[:, None]; e = lp-np.exp(lh)/b; e -= e.max(1, keepdims=True); w = np.exp(e); w /= w.sum(1, keepdims=True)
    lh = np.where(w > 0, lh, -np.inf); top = lh.max(1); h = np.exp(lh-top[:, None])       # unit: the largest rate among the living, so that squares cannot overflow
    mm = (w*h).sum(1); g = (w*b*h).sum(1); vv = (w*(h-mm[:, None])**2).sum(1); d = 1-np.exp(top)*vv/g; g = g*np.exp(top)
    assert np.isfinite(d).all(), "a value is not a number"
    return d, g
# (ii) that formula against differences of -S'/S at 60 digits: mu' = g d
mp.dps = 60; compared = [0, 0]
def mu_def(a, b, lp, x):
    P = [mexp(mpf(l)) for l in lp]; H_ = [mpf(u)*mexp(mpf(c)*x) for u, c in zip(a, b)]
    W = [k*mexp(-u/mpf(c)) for k, u, c in zip(P, H_, b)]; return sum(u*k for u, k in zip(H_, W))/sum(W)
for i in range(600):
    n = 2+i % 2; b = np.r_[1., np.exp(rng.uniform(.2, 2, n-1))]; a = np.exp(rng.uniform(-1, 3, n)); lp = rng.normal(0, 3, n); x = rng.uniform(-2, 1.5)
    if i % 4 > 1: xs = np.linspace(-2, 1.5, 400); x = xs[slope(a, b, lp, xs)[0].argmin()]        # every other pair: where the fall is steepest
    dd, gg = slope(a, b, lp, np.array([x])); hh = mpf(10)**-15
    true = (mu_def(a, b, lp, mpf(x)+hh)-mu_def(a, b, lp, mpf(x)-hh))/(2*hh)
    assert abs(true-mpf(float(dd[0]*gg[0]))) <= 1e-8*(abs(true)+abs(float(gg[0]))), "slope formula against the definition"
    compared[int(true < 0)] += 1
assert min(compared) > 50; print("slope formula agrees with differences of the rate; rising, falling points:", compared)
# (iv) search
longer = 0
def count(d):
    d = d[np.abs(d) > 1e-9]; return int((np.sign(d[1:]) != np.sign(d[:-1])).sum())
def turns(a, b, lp, N=16000):
    global longer
    b = np.asarray(b, float); lo = min((np.log(1e-9)-np.log(a))/b); hi = max((np.log(1e5)-np.log(a/b))/b)+1
    x = np.linspace(lo, hi, N); d = slope(a, b, lp, x)[0]
    if d[-1] < 0:           # the window ends inside the last falling stretch: go on in steps until the rate rises again
        longer += 1; step = 5/b.max()
        while d[-1] < 0:
            assert b.max()*(hi+step)+np.log(a).max() < 690, "window cannot be made longer without overflow"
            d = np.r_[d, slope(a, b, lp, np.linspace(hi, hi+step, N//4))[0]]; hi += step
    assert d[0] > 0 and d[-1] > 0, "window too short"
    c = count(d); assert c % 2 == 0, "odd number of turns"; return c
assert turns(np.array([.0033, .000134]), [1, 1.25], np.log([1, .0013]), 200000) == 4, "example of 5.5"
# a case (found with seed 3) in which the first window ends inside the last falling stretch; also seen from the definition at 60 digits
case = np.array([146.94212180775514, 59.67212170571213, 7.890204334005935e-14]), np.array([1, 1.1339444592436123, 10.839921944374924]), np.array([604.554160016603, 255.92660537637454, 5.32164630433486])
assert turns(*case) == 6 and longer == 1, "the window was not made longer"
r1, r2, r3 = (mu_def(*case, mpf(u)) for u in ("7.6579", "7.7", "7.8")); assert r1 > r2 < r3, "last fall of that case, from the definition"
longer = 0
for n, N in ((2, N2), (3, N3)):
    hist = {}; best = (0, None); far = 0
    for _ in range(N):
        if best[1] is not None and rng.random() < .6:
            a, b, lp = best[1]; sc = rng.choice([.01, .1, .5])
            a = a*np.exp(sc*rng.normal(size=n)); b = b*np.exp(.3*sc*rng.normal(size=n)); lp = lp+3*sc*rng.normal(size=n)
        else:
            far += 1; b = np.exp(np.sort(rng.uniform(0, rng.choice([.3, 1, 2.5]), n))); b /= b[0]
            t0s = rng.uniform(0, 1.5, 1); H0 = np.exp(rng.uniform(0, 7)); a = H0*np.exp(-b*np.cumsum(rng.exponential(.7, n)))
            lp = rng.normal(0, rng.choice([1, 5, 30]), n)
            if rng.random() < .5: lp = lp+a*np.exp(b*t0s)/b
        c = turns(a, b, lp); hist[c] = hist.get(c, 0)+1
        if c > best[0]: best = (c, (a, b, lp))
    print("different paces, n", n, "seed", seed, "cases", N, "of these new starts", far, "| turns: cases", dict(sorted(hist.items())), flush=True)
    assert sum(hist.values()) == N and max(hist) == 4*(n-1), "largest number of turns found is not 4(n-1)"
print("windows that had to be made longer: 1 fixed case, random cases:", longer); print("check_slopes: PASSED")
