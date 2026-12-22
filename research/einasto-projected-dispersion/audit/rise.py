"""How large is the central depression just above the transition?
Uses shape.py (45-digit numerics, not a proof). For each index: the radius of
the maximum in units where rho = exp(-r^(1/n)), and the relative increase of
the line-of-sight dispersion sigma from the centre to that maximum.
Also prints S = sigma^2 for n = 3/5 at four radii."""
from mpmath import mp, mpf, sqrt, nstr
import shape
mp.dps = 45
print('n = 3/5, squared dispersion S')
for R in ('1e-15', '0.01', '1', '2'):
    print('  R', R, 'S', nstr(shape.moments(mpf(3)/5, mpf(R)**2)[0], 12))
print('n, radius of the maximum, relative rise of sigma')
for s in ('0.63', '0.65', '0.7', '0.8', '1'):
    n = mpf(s)
    lo, hi = mpf('1e-14'), mpf(100)
    for _ in range(100):
        t = sqrt(lo*hi)
        if shape.moments(n, t)[1] > 0:
            lo = t
        else:
            hi = t
    centre = shape.moments(n, mpf('1e-60'))[0]
    top = shape.moments(n, lo)[0]
    print(' ', s, nstr(sqrt(lo), 5), nstr(sqrt(top/centre) - 1, 4))
