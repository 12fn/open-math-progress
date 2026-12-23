"""Floating-point illustration for README.md, not a proof. Long-time means of x^2 z, divided by beta(r-1)^2.
Needs numpy and scipy. Takes about a minute."""
import numpy as np
from scipy.integrate import solve_ivp


def run(s, b, r, start, skip, T):
    """Mean of x^2 z / (beta(r-1)^2) over [skip, skip+T], and the largest later distance of z/(r-1) from 1."""
    def f(t, u):
        x, y, z, I = u
        return [s*(y-x), r*x-y-x*z, x*y-b*z, x*x*z]
    a = solve_ivp(f, (0, skip), list(start)+[0], method='DOP853', rtol=1e-10, atol=1e-10).y[:, -1] if skip else np.array(list(start)+[0.])
    a[3] = 0
    c = solve_ivp(f, (0, T), a, method='DOP853', rtol=1e-10, atol=1e-10)
    return c.y[3, -1]/T/(b*(r-1)**2), abs(c.y[2, len(c.t)//2:]/(r-1)-1).max()


rH = lambda s, b: s*(s+b+3)/(s-b-1)
print('sigma  beta     r        start            mean/bound   z moves?')
for s, b, r, st, sk, T in [(1.9, 1, 200, (1, 2, 139.3), 300, 2000), (1.9, 1, 200, (4, 2.7, 199), 300, 200),
                           (3.6, 8/3, 80, (1, 2, 55.3), 300, 1000), (3.6, 8/3, 80, (4, 2.7, 79), 300, 1000),
                           (10, 8/3, 0.99*rH(10, 8/3), (1, 1, 1), 50, 1000), (10, 8/3, 4*rH(10, 8/3), (1, 1, 1), 50, 300)]:
    m, d = run(s, b, r, st, sk, T)
    print(f'{s:<6} {b:<8.4g} {r:<8.5g} {str(st):<16} {m:.4f}       {"yes" if d > 1e-3 else "no, steady state"}', flush=True)
print('A finite-time mean can exceed the bound (sigma = 10, beta = 8/3, r = 20, start (30, 30, 40)):')
for T in (0.1, 1, 10, 100, 1000):
    print('  T =', T, ' mean/bound = %.4f' % run(10, 8/3, 20, (30, 30, 40), 0, T)[0], flush=True)
