"""Independent symmetric shooting for the claimed families (audit, not the grind's code).
Textbook R^4 KS model from ks.py (dt/ds = r). Physical start at an apex-type
symmetric point P1 (y=0, xdot=0, zdot=0) or P3 (x=0, ydot=0, zdot=0).
Transfers are counted by zeros of zdot: downward zero = P passage, upward = C passage.
Target: after d transfers the state must be R1- or R3-fixed (zdot=0 by the event)."""
import sys, numpy as np
from scipy.integrate import solve_ivp
from ks import f_rhs, f_phys, indices, gam

def ks_from_phys(x, y, z, vx, vy, vz):
    px, py, pz = vx - y, vy + x, vz
    Q1, Q2, Q3 = z, x, y
    r = np.sqrt(x*x + y*y + z*z)
    if Q1 >= 0:
        u1 = np.sqrt((r + Q1) / 2); u = np.array([u1, Q2/(2*u1), Q3/(2*u1), 0.0])
    else:
        u2 = np.sqrt((r - Q1) / 2); u = np.array([Q2/(2*u2), u2, 0.0, Q3/(2*u2)])
    Lm = np.array([[u[0], -u[1], -u[2], u[3]], [u[1], u[0], -u[3], -u[2]],
                   [u[2], u[3], u[0], u[1]], [u[3], -u[2], u[1], -u[0]]])
    Q = Lm @ u
    assert np.allclose(Q[:3], [Q1, Q2, Q3], atol=1e-14), (Q, Q1, Q2, Q3)
    w = 2 * Lm.T @ np.array([pz, px, py, 0.0])
    return np.concatenate([u, w])

def energy_gamma(x, y, z, vx, vy, vz):
    r = np.sqrt(x*x+y*y+z*z)
    H = (vx*vx+vy*vy+vz*vz)/2 - 1/r + (z*z - 3*x*x)/2
    return -2*H

def phys(Y):
    X, Yv, Zv, pX, pY, pZ, r = f_phys(Y)
    return np.array([X, Yv, Zv, pX + Yv, pY - X, pZ, r])  # positions, velocities, r

def rhs(s, Y, g):
    return np.array(f_rhs(Y, g), dtype=float)

def zdot(s, Y, g):
    return f_phys(Y)[5]

def run(state0, d, smax=None, dense=False, rtol=1e-12):
    """Integrate until the d-th transfer (zero of zdot). Returns list of event states."""
    g = energy_gamma(*state0)
    Y0 = ks_from_phys(*state0)
    zdot.terminal = False
    evs = []; s0 = 0.0; Y = Y0; minr = np.inf; tphys = 0.0
    # integrate in chunks, collecting events (skip the start event)
    chunk = 0.5
    out = []
    while len(out) < d:
        sol = solve_ivp(rhs, [s0, s0+chunk], Y, args=(g,), method='DOP853', rtol=rtol,
                        atol=1e-14, events=zdot, dense_output=True)
        for te, ye in zip(sol.t_events[0], sol.y_events[0]):
            if te < 1e-9:
                continue
            out.append((te, ye.copy()))
            if len(out) == d:
                break
        # min r over the chunk
        ss = np.linspace(s0, sol.t[-1] if len(out) < d else out[-1][0], 400)
        rr = np.array([np.sum(sol.sol(si)[:4]**2) for si in ss])
        minr = min(minr, rr.min())
        s0 = sol.t[-1]; Y = sol.y[:, -1]
    return out, g, minr

def residual(z0, v0, x0, src, tgt, d):
    if src == 1:
        st = (x0, 0.0, z0, 0.0, v0, 0.0)
    else:
        st = (0.0, x0, z0, v0, 0.0, 0.0)
    out, g, minr = run(st, d)
    p = phys(out[-1][1])
    if tgt == 1:
        res = np.array([p[1], p[3]])   # y, xdot
    else:
        res = np.array([p[0], p[4]])   # x, ydot
    return res, g, minr, p, out

def newton(z0, v0, x0, src, tgt, d, it=12):
    for k in range(it):
        res, g, minr, p, out = residual(z0, v0, x0, src, tgt, d)
        sc = np.array([1.0, max(1.0, abs(p[3]) + abs(p[4]))])
        hz, hv = 1e-7, 1e-7 * max(abs(v0), 1e-3)
        r1 = residual(z0 + hz, v0, x0, src, tgt, d)[0]
        r2 = residual(z0, v0 + hv, x0, src, tgt, d)[0]
        J = np.column_stack([(r1 - res) / hz, (r2 - res) / hv])
        step = np.linalg.solve(J / sc[:, None], -res / sc)
        z0 += step[0]; v0 += step[1]
        if np.max(np.abs(res / sc)) < 1e-11:
            break
    return z0, v0, res / sc, g, minr, p, out
