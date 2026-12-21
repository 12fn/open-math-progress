"""Independent numerical continuation of the two q=8 branches, via ks.py (own KS model)."""
import numpy as np
from scipy.integrate import solve_ivp
from ks import rhs, phys, to_ks, _f, _K, TOL
from mono_const import HSTAR, GSTAR, TSTAR

def H_of(x, y, z, px, py, pz):
    r = np.sqrt(x*x+y*y+z*z)
    return 0.5*(px*px+py*py+pz*pz) - 1/r + y*px - x*py + 0.5*(r*r-3*x*x)

def rhs_t(s, Y, g):
    d = rhs(s, Y[:8], g)
    return np.concatenate([d, [np.dot(Y[:4], Y[:4])]])

def run(y0, g, kind, count, smax=None):
    """Integrate until the `count`-th symmetric event.
    kind 'apex': pz crosses + -> - with z > 0.2.
    kind 'peri': r' crosses - -> + with r < 0.05."""
    smax = smax or 2.9*count + 1.5
    if kind == 'apex':
        ev = lambda s, Y, g: (np.array([[Y[0], -Y[1], -Y[2], Y[3]]]) @ Y[4:8])[0]  # Lw[0] = 2 r pz
        ev.direction = -1
    else:
        ev = lambda s, Y, g: np.dot(Y[:4], np.array(_f(Y[:8], g)[:4], dtype=float))
        ev.direction = 1
    out = []
    Y0 = np.concatenate([y0, [0.0]])
    sol = solve_ivp(rhs_t, (0.0, smax), Y0, args=(g,), events=ev, **TOL)
    for t, Y in zip(sol.t_events[0], sol.y_events[0]):
        if t < 1e-6:
            continue
        p = phys(Y[:8])
        ok = (p[2] > 0.2) if kind == 'apex' else (p[6] < 0.05)
        if ok:
            out.append((t, Y))
    if len(out) < count:
        raise RuntimeError("events %d" % len(out))
    out = out[:count]
    return out

def initial(x0, z0, py0):
    r = np.sqrt(x0*x0+z0*z0)
    g = -2*H_of(x0, 0.0, z0, 0.0, py0, 0.0)
    return to_ks(x0, 0.0, z0, 0.0, py0, 0.0), g

def residual(x0, z0, py0, kind):
    y0, g = initial(x0, z0, py0)
    t, Y = run(y0, g, kind, 2)[-1]
    p = phys(Y[:8])
    return np.array([p[0], p[4]]), g, t, Y, p   # x and py at the quarter point

def newton(fixed, guess, kind, unk_names):
    v = np.array(guess, float)
    def F(v):
        if kind == 'apex':
            return residual(fixed, v[0], v[1], kind)
        return residual(v[0], fixed, v[1], kind)
    for it in range(25):
        res, g, t, Y, p = F(v)
        nrm = np.max(np.abs(res))
        if nrm < 1e-13 or (it > 0 and nrm < 1e-11*max(1,abs(v[1]))):
            break
        Jm = np.zeros((2, 2))
        for j in range(2):
            dv = np.zeros(2); dv[j] = 1e-7 * max(abs(v[j]), 1e-3)
            Jm[:, j] = (F(v + dv)[0] - F(v - dv)[0]) / (2 * dv[j])
        step = np.linalg.solve(Jm, res)
        lam = 1.0
        while lam > 1e-4:
            try:
                if np.max(np.abs(F(v - lam*step)[0])) < nrm:
                    break
            except RuntimeError:
                pass
            lam /= 2
        v = v - lam*step
    res, g, t, Y, p = F(v)
    return v, res, g, t, p, (np.linalg.cond(Jm) if it else 0.0)

def py_from(x0, z0, g):
    r = np.sqrt(x0*x0+z0*z0)
    c = -1/r + 0.5*(r*r-3*x0*x0) + g/2
    return x0 - np.sqrt(x0*x0 - 2*c)

def newtonB(z0, guess):
    """unknowns (x0, Gamma); py0 from energy (negative root)."""
    v = np.array(guess, float)
    F = lambda v: residual(v[0], z0, py_from(v[0], z0, v[1]), 'peri')
    for it in range(30):
        res, g, t, Y, p = F(v)
        nrm = np.max(np.abs(res))
        if nrm < 1e-11:
            break
        Jm = np.zeros((2, 2))
        for j, d in enumerate([1e-6*abs(z0)**1.5, 1e-7]):
            dv = np.zeros(2); dv[j] = d
            Jm[:, j] = (F(v + dv)[0] - F(v - dv)[0]) / (2 * d)
        step = np.linalg.solve(Jm, res)
        lam = 1.0
        while lam > 1e-4:
            try:
                if np.max(np.abs(F(v - lam*step)[0])) < nrm:
                    break
            except RuntimeError:
                pass
            lam /= 2
        v = v - lam*step
    res, g, t, Y, p = F(v)
    return v, res, g, t, p
