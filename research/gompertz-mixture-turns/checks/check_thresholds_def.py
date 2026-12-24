"""Sections 4.2, 4.3 and 5.4 of proof.md from the definitions, separate from check_common.py and check_slopes.py. Falls are read
off values of the rate (deaths per survivor, by differences, 40 digits). The function Phi of section 5 is tied to the slope of the
rate itself, and its convexity is read off differences. Floating point: evidence, not proof."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("usage: check_thresholds_def.py")
import random
from mpmath import mp, mpf, exp, log, sqrt, isfinite
mp.dps = 40; random.seed(11); U = random.uniform
def r(p, th, z):        # rate per unit b, t = ln z
    S = lambda t: sum(a*exp(-x*exp(t)) for a, x in zip(p, th)); t = log(z); h = mpf(10)**-12
    v = -(S(t+h)-S(t-h))/(2*h)/S(t); assert isfinite(v), "a value is not a number"; return v
def bounds(z, a, rho):  # at a fall, both bounds of 4.2 must hold (smallest th = 1, a = rate / b)
    assert z > 1/(sqrt(rho)-1)**2, "4.2 bound on z"
    assert a > 4*rho/(rho-1)**2, "4.2 bound on the rate"
falls = 0
for _ in range(400):
    n = random.choice([2, 3, 4]); rho = exp(mpf(U(.3, 3.5))); th = [mpf(1)]+sorted(1+(rho-1)*mpf(U(0, 1)) for _ in range(n-2))+[rho]
    p = [exp(mpf(U(-8, 8))) for _ in th]; k = rho/(rho-1)
    for _ in range(25):
        z = exp(mpf(U(-3, 4))); a = r(p, th, z); b = r(p, th, z*(1+mpf(10)**-9))
        if b < a:
            falls += 1; bounds(z, a, rho)
            assert sum(x*y for x, y in zip(p[1:], th[1:]))/p[0] > k*exp(1+k), "4.3 condition on shares"
assert falls > 200
# the bounds of 4.2 are attained in the limit: falls 0.1 % above them exist, and those falls must satisfy them too
near = 0
for rho in (mpf(2), mpf(9), mpf(50)):
    for which, E in (("z", sqrt(rho)), ("rate", 2*rho/(rho+1))):
        z = E/((E-1)*(rho-E))*mpf('1.001'); w = (E-1)/(rho-1); p = [(1-w)*exp(z), w*exp(rho*z)]; th = [mpf(1), rho]
        a = r(p, th, z); assert r(p, th, z*(1+mpf(10)**-9)) < a, "no fall just above the bound"
        bounds(z, a, rho); near += 1
        if which == "z": assert abs(z*(sqrt(rho)-1)**2-1) < mpf('.0011'), "4.2 bound on z is not attained"
        else: assert abs(a*(rho-1)**2/(4*rho)-1) < mpf('.0011'), "4.2 bound on the rate is not attained"
assert near == 6; print("4.2, 4.3: falls seen", falls, "and", near, "within 0.11 % of a bound")
# section 5, two groups with paces 1 and m
mp.dps = 160; cnt = [0, 0, 0]; sign = [0, 0]; skipped = 0
for _ in range(4000):
    m = mpf(U(1.01, 2)) if random.random() < .5 else 2+mpf(random.expovariate(.7)); a1 = mpf(1); a2 = exp(mpf(U(-12, 1))); be = mpf(U(-15, 15))
    H = lambda t: (a1*exp(t), a2*exp(m*t)); L = lambda t: be+H(t)[0]-H(t)[1]/m
    def Phi(t):
        x, y = H(t); l = L(t); return (x*(1+exp(-l))+m*y*(1+exp(l)))/(x-y)**2
    def mu(t):
        x, y = H(t); s1 = exp(-x); s2 = exp(be-y/m); return (x*s1+y*s2)/(s1+s2)
    t0 = -log(a2)/(m-1); t = t0+mpf(U(-6, 1.5)); x, y = H(t)
    if random.random() < .5: be = mpf(U(-3, 3))-x+y/m        # half of the cases: both groups are present at t
    if abs(t-t0) < .01 or x > 1e4 or y > 1e4: skipped += 1; continue
    # mu' = S_1 S_2/(S_1+S_2)^2 d^2 (Phi - 1)
    h = mpf(10)**-25; slope = (mu(t+h)-mu(t-h))/(2*h); s = exp(L(t)); f = Phi(t); assert isfinite(slope) and isfinite(f), "a value is not a number"
    want = s/(1+s)**2*(x-y)**2*(f-1); assert abs(slope-want) < mpf(10)**-30*(x+m*y), "Phi does not give the slope of the rate"
    sign[int(f < 1)] += 1
    if t < t0 and m >= 2 and x-y < sqrt(x)+sqrt(m*y):
        assert f >= 1, "a fall outside J"; continue
    f = [Phi(t+i*h) for i in (-1, 0, 1)]; l = [L(t+i*h) for i in (-1, 0, 1)]
    dd = ((f[2]-f[1])/(l[2]-l[1])-(f[1]-f[0])/(l[1]-l[0]))/((l[2]-l[0])/2)
    assert dd > 0, "Phi is not convex in L"; cnt[2 if t > t0 else (0 if m < 2 else 1)] += 1
assert min(cnt) > 100 and min(sign) > 100, "too few cases of one kind"
print("section 5: Phi gives the slope of the rate; points rising, falling", sign, "| convex: before t0 with m < 2, before t0 on J, after t0", cnt, "| skipped", skipped)
print("check_thresholds_def: PASSED")
