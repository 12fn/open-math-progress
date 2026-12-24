"""Common baseline once more, from the definition: S(t) = sum p_i exp(-H_i(t)), rate = -S'(t)/S(t), with S' by a central difference
at 60 digits; turns are read off the values of the rate. Shares no code with check_common.py. The last part tests the chain of
integrals behind Theorem A in exact fractions."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("usage: check_def.py")
import random
from fractions import Fraction as Fr
from mpmath import mp, mpf, exp, log, isfinite
mp.dps = 60; random.seed(5)
def alt(v):
    assert len(v) > 50 and (isinstance(v[0], Fr) or all(isfinite(x) for x in v)), "a value is not a number"
    k = 0; d = 0
    for x, y in zip(v, v[1:]):
        if y != x:
            e = 1 if y > x else -1
            if d and e != d: k += 1
            d = e
    return k
def rate(S, t, h=mpf(10)**-18): return -(S(t+h)-S(t-h))/(2*h)/S(t)
def grid(lo, hi, m): return [mpf(lo)+(mpf(hi)-lo)*i/m for i in range(m+1)]
done = 0
# Gompertz, example that reaches the bound: b = 1/10, group rates b L^i e^(bt)
for n in (2, 3, 4):
    L = mpf(1000); b = mpf(1)/10
    S = lambda t: sum(exp(-L**i*exp(b*t)) for i in range(n))
    c = alt([rate(S, t) for t in grid(-10*float(log(L))*(n-.4), 10*float(log(L)), 900)]); assert c == 2*(n-1), "Gompertz example"
    print("Gompertz, n", n, "turns", c); done += 1
# Weibull shape k in t: H = th t^k
for k in (mpf(3)/2, mpf(4)):
    for n in (2, 3):
        L = mpf(10)**6
        S = lambda t: sum(exp(-L**i*t**k) for i in range(n))
        ts = [exp(x/k) for x in grid(-float(log(L))*(n-.4), float(log(L))*.6, 1500)]
        c = alt([rate(S, t, t*mpf(10)**-18) for t in ts]); assert c == 2*(n-1), "Weibull example"
        print("Weibull, shape", float(k), "n", n, "turns", c); done += 1
assert done == 7
# random Gompertz mixtures: the bound only
mx = {}
for _ in range(150):
    n = random.choice([2, 3, 4]); lt = sorted(random.uniform(0, 8) for _ in range(n)); p = [exp(mpf(random.uniform(0, 12))) for _ in range(n)]
    th = [exp(mpf(x)) for x in lt]; S = lambda t: sum(pi*exp(-x*exp(t)) for pi, x in zip(p, th))
    c = alt([rate(S, t) for t in grid(-10, 4, 250)]); assert c <= 2*(n-1), "Theorem B"; mx[n, c] = mx.get((n, c), 0)+1
assert sum(mx.values()) == 150 and {n for n, _ in mx} == {2, 3, 4}
print("random mixtures, (n, turns): cases", dict(sorted(mx.items())))
# 4.1 for two Gompertz groups, 1 % on either side of the critical share
sides = 0
for rho in (mpf(3)/2, mpf(3), mpf(20)):
    crit = exp(2*(rho+1)/(rho-1))/rho; z0 = (log(crit)+log(rho))/(rho-1)
    for f, want in ((mpf('0.99'), 0), (mpf('1.01'), 2)):
        S = lambda t: exp(-exp(t))+f*crit*exp(-rho*exp(t))
        c = alt([rate(S, t) for t in grid(float(log(z0))-1, float(log(z0))+1, 800)]); assert c == want, "4.1 closed form"; sides += 1
assert sides == 6; print("4.1 closed form: right on both sides,", sides, "cases")
# the chain int (y-th)_+^N dP / int (y-th)_+^N dQ of Theorem A, exact, N = 0..5
chains = 0
for _ in range(60):
    n = random.choice([2, 3, 4]); th = sorted(random.sample(range(1, 200), n)); p = [Fr(random.randint(1, 50)) for _ in th]
    ys = [Fr(th[0])+Fr(j, 3)+Fr(1, 7) for j in range(0, 900)]
    for N in range(0, 6):
        v = [sum(pi*x*(y-x)**N for pi, x in zip(p, th) if x < y)/(sum(pi*(y-x)**(N+1) for pi, x in zip(p, th) if x < y)) for y in ys]
        assert alt(v) <= 2*(n-1), "chain of integrals"; chains += 1
assert chains == 360; print("chain of integrals: exact,", chains, "cases")
print("check_def: PASSED")
