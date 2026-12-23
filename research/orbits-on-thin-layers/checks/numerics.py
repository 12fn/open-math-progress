#!/usr/bin/env python3
"""Floating-point illustrations of Theorems 6 and 7 of proof.md (not part of any proof).
Work by Anthropic Claude."""
import numpy as np
from scipy.integrate import solve_ivp, quad
def bounce(rhs, y, il, ip, T, dtmax=np.inf, rec=None, stop=None):
    """integrate with elastic reflection y[ip]->-y[ip] at y[il]=0; y[il]>=0."""
    t = 0.; n = 0
    ev = lambda s, u: u[il]
    ev.terminal = True; ev.direction = -1
    while t < T:
        # the first step must land inside the arc, else the event at the start is found again
        fl = 2*y[ip]/abs(rhs(t, y)[ip]) if y[il] == 0 else np.inf
        s = solve_ivp(rhs, (t, T), y, method='DOP853', rtol=1e-10, atol=1e-13, events=ev,
                      max_step=min(dtmax, 0.3*fl))
        t = s.t[-1]; y = s.y[:, -1].copy()
        if rec: rec(s.t, s.y)
        if s.status == 1: y[il] = 0.; y[ip] = abs(y[ip]); n += 1
        if stop and stop(y): break
    return t, y, n
# ---- precession on the round shell: n in S^2, J, l, p; energy^2 = 2, |J| ~ 1, k0 = 1, kappa = 1 + n_z^2
E2 = 2.
def rhsP(t, u):
    n, J, l, p = u[:3], u[3:6], u[6], u[7]
    k = 1 + n[2]**2; w = 1 - k*l; J2 = J@J
    dF = np.array([0, 0, J2*l/w**3*2*n[2]])
    return np.r_[np.cross(J, n)/w**2, -np.cross(n, dF), p, -(J2*k/w**3 + E2/(1 + l)**3)]
def prec(eps, c, inc=np.pi/4):
    J0 = np.array([0, -np.sin(inc), np.cos(inc)]); n0 = np.array([1., 0, 0])
    jj = E2 - 1 - eps**2                      # normalisation g(u,u) = -1
    u = np.r_[n0, J0*np.sqrt(jj), 0, eps]; T = c/(eps**2/2); lm = [0]
    t, u, nb = bounce(rhsP, u, 6, 7, T, rec=lambda s, y: lm.__setitem__(0, max(lm[0], y[6].max())))
    J = u[3:6]; ang = np.arctan2(J[0], -J[1])
    av = lambda ci: quad(lambda s: (3 + (1 - ci**2)*np.sin(s)**2)**(2/3), 0, 2*np.pi, epsabs=1e-13)[0]/(2*np.pi)
    ci = np.cos(inc); h = 1e-4; pred = (av(ci + h) - av(ci - h))/(2*h)/3**(2/3)   # a = 3 at the start
    return nb, ang, pred*c, lm[0]/eps**2
print("precession: orbit started eps off the layer, run for time c/E0, c = 2")
for eps in (0.2, 0.1, 0.05):
    nb, ang, pred, lm = prec(eps, 2.)
    print("  eps=%.3f bounces=%d node angle=%.5f predicted=%.5f max|l|/eps^2=%.4f" % (eps, nb, ang, pred, lm))
# ---- displaced Schwarzschild disk m=13/2, a=5; ray form x'' = grad(n^2)/2, n^2 = C(E^2/A-1)
m, a, r0 = 6.5, 5., 12.; EE = 5013/4325; L2 = 135000/173
def dn2(q, E2):
    f = m/(2*q); A = ((1-f)/(1+f))**2; C = (1+f)**4; d = -f/q
    dA = 2*(1-f)/(1+f)*(-2/(1+f)**2)*d; dC = 4*(1+f)**3*d
    return C*(E2/A - 1), dC*(E2/A - 1) - C*E2*dA/A**2
def rhsD(t, u):
    X = np.array([u[0], u[1], u[2] + a]); q = np.sqrt(X@X)
    return np.r_[u[3:6], dn2(q, EE)[1]/(2*q)*X]
print("disk: circular orbit r=12, E^2=5013/4325, started at r=12, z=0 with vertical ray speed eps, radial 3 eps")
for eps in (0.02, 0.005, 0.001):
    r = r0; n2 = dn2(np.hypot(r, a), EE)[0]
    vr = 3*eps; vt = np.sqrt(n2 - vr**2 - eps**2); zz = []
    def rec(s, y): zz.append((s[-1], y[2].max(), np.hypot(y[0, -1], y[1, -1])))
    t, u, nb = bounce(rhsD, np.array([r, 0, 0, vr, vt, eps]), 2, 5, 4e5, rec=rec, stop=lambda y: False)
    print("  eps=%.3f bounces=%d first max z=%.2e, at s=%.1e: r=%.3e z=%.3e, z/r=%.4f" %
          (eps, nb, zz[0][1], t, np.hypot(u[0], u[1]), u[2], u[2]/np.hypot(u[0], u[1])))
