#!/usr/bin/env python3
"""Numerical check of the remainder orders in (4.1) of proof.md for one sample Hamiltonian
(30 digits; an illustration, not a proof). Both ratios must stay bounded as eta -> 0.
Work by Anthropic Claude."""
from mpmath import mp, mpf, odefun, findroot, sin, cos, sqrt, quad
mp.dps = 30
a = lambda t, J: 2 + sin(t) + J*cos(t)/2      # F = J(1+J/2) + a l + 0.3 cos(2 theta) l^2, lambda = 1
def flight(t0, eta):
    J0 = -1 + sqrt(1 - eta**2)
    f = lambda s, y: [1 + y[1] + y[2]*cos(y[0])/2,
        -(y[2]*(cos(y[0]) - y[1]*sin(y[0])/2) - y[2]**2*mpf('.6')*sin(2*y[0])),
        y[3], -(a(y[0], y[1]) + mpf('.6')*cos(2*y[0])*y[2])]
    sol = odefun(f, 0, [t0, J0, mpf(0), eta])
    y = sol(findroot(lambda s: sol(s)[2]/s, 2*eta/a(t0, J0)))
    return y[0], abs(y[3])
a0 = lambda t: 2 + sin(t)
for eta in ('0.08', '0.04', '0.02'):
    e = mpf(eta); t = mpf('.7'); t1, e1 = flight(t, e)
    y = 2*e*a0(t)**(-mpf(1)/3); y1 = 2*e1*a0(t1)**(-mpf(1)/3)
    dx = quad(lambda s: a0(s)**(mpf(2)/3), [t, t1])
    print("eta=%s (x1-x-y)/y^2 = %s  (y1-y)/y^3 = %s" % (eta, mp.nstr((dx - y)/y**2, 6), mp.nstr((y1 - y)/y**3, 6)))
