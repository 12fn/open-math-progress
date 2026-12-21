"""Own nonlinear shooting of the apex family at q=400, p=49 (n=100), in my textbook KS model.
Start on Fix(R1): y=0, px=pz=0, at an apex.  Target after n apex passages: Fix(R3): x=0, py=0."""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from ks import f_rhs, f_phys
import sympy as sp

q, p = int(sys.argv[1]), int(sys.argv[2])
n = q // 4
hstar = float(sys.argv[3])
x0 = float(sys.argv[4])

def ks_init(x0, z0, py0):
    rr = np.hypot(z0, x0)
    u1 = np.sqrt((rr + z0) / 2); u2 = x0 / (2 * u1)
    u = np.array([u1, u2, 0.0, 0.0])
    Lm = np.array([[u[0], -u[1], -u[2], u[3]], [u[1], u[0], -u[3], -u[2]],
                   [u[2], u[3], u[0], u[1]], [u[3], -u[2], u[1], -u[0]]])
    pk = np.array([0.0, 0.0, py0, 0.0])          # (pZ, pX, pY, 0)
    w = 2 * Lm.T @ pk
    # energy -> Gamma = -2H
    rp = rr
    H = 0.5 * py0**2 - 1 / rp + 0 * 0 - x0 * py0 + 0.5 * (rp**2 - 3 * x0**2)
    return np.concatenate([u, w]), -2 * H

def apex_event(s, y):
    # pZ * 2r = (L w)_1 = u1 w1 - u2 w2 - u3 w3 + u4 w4
    return y[0]*y[4] - y[1]*y[5] - y[2]*y[6] + y[3]*y[7]
apex_event.direction = -1

def run(y0, g, count, record=False):
    ys, rmin, s0 = [], np.inf, 0.0
    y = y0
    for k in range(count):
        # step past the current apex then find the next one
        sol = solve_ivp(lambda s, yy: np.array(f_rhs(yy, g), float), [0, 6], y, method='DOP853',
                        rtol=1e-12, atol=1e-13, events=apex_event, dense_output=record)
        te = [t for t in sol.t_events[0] if t > 1e-6]
        ye = [yy for t, yy in zip(sol.t_events[0], sol.y_events[0]) if t > 1e-6]
        if not te:
            raise RuntimeError("no apex")
        y = ye[0]
        if record:
            ss = np.linspace(0, te[0], 400)
            rmin = min(rmin, min(np.sum(sol.sol(ss)[:4]**2, axis=0)))
            ys.append(np.array(f_phys(y), float))
    return y, ys, rmin

def resid(v):
    z0, py0 = v
    y0, g = ks_init(x0, z0, py0)
    y, _, _ = run(y0, g, n)
    X, Y, Z, pX, pY, pZ, r = f_phys(y)
    return np.array([X, pY]), Z

v = np.array([hstar, 2.2 * x0 / (2 * hstar)])
for it in range(12):
    R, Z = resid(v)
    print(it, v, R, "zR3", Z, flush=True)
    if np.max(np.abs(R)) < 1e-11:
        break
    J = np.zeros((2, 2))
    for j, e in enumerate([1e-7, 1e-7 * x0]):
        dv = np.zeros(2); dv[j] = e
        J[:, j] = (resid(v + dv)[0] - R) / e
    v = v - np.linalg.solve(J, R)

z0, py0 = v
y0, g = ks_init(x0, z0, py0)
phys0 = np.array(f_phys(y0), float)
yq, ys, rmin = run(y0, g, q, record=True)
d = [np.linalg.norm(np.array(s)[:6] - phys0[:6]) for s in ys]
print("Gamma", g, "Gamma(h*)", 2 / hstar - hstar**2, "z0-h*", z0 - hstar, "py0/x0", py0 / x0)
print("closure |phys(q apexes) - start|", d[-1])
print("min over m<q of |return_m - start|", min(d[:-1]), "at m =", 1 + int(np.argmin(d[:-1])))
print("half period m=2n state (expect Z: x->-x, y->-y)", ys[2 * n - 1][:6], "start", phys0[:6])
print("min r along q periods", rmin)
