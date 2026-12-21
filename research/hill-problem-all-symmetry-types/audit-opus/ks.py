"""Independent numerics: textbook KS (u,w in R^4), sympy-generated equations.
Physical labels: Hill (X,Y,Zv); KS privileged axis Q1 = vertical Zv, Q2 = X, Q3 = Y.
H = |p|^2/2 - 1/r + Y pX - X pY + (r^2 - 3 X^2)/2.  K = r (H + Gam/2), ds = dt / r.
Shares no code or equations with the grind (their KS is complex Hopf with dt/ds = 2r)."""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

u = sp.symbols('u1:5'); w = sp.symbols('w1:5'); G = sp.Symbol('G')
u1, u2, u3, u4 = u
L = sp.Matrix([[u1, -u2, -u3, u4], [u2, u1, -u4, -u3], [u3, u4, u1, u2], [u4, -u3, u2, -u1]])
Q = L * sp.Matrix(u)
r = sum(x**2 for x in u)
P = (L * sp.Matrix(w)) / (2 * r)
Zv, X, Y = Q[0], Q[1], Q[2]
pZ, pX, pY = P[0], P[1], P[2]
# P[3] is the KS bilinear form, zero on the constraint
H = (pZ**2 + pX**2 + pY**2 + P[3]**2) / 2 - 1 / r + Y * pX - X * pY + (r**2 - 3 * X**2) / 2
K = sp.expand(sp.cancel(sp.expand(r * (H + G / 2))))
z = list(u) + list(w)
assert K.is_polynomial(*z, G), 'K not polynomial'
rhs = [sp.diff(K, wi) for wi in w] + [-sp.diff(K, ui) for ui in u]
Jac = sp.Matrix(rhs).jacobian(z)
f_rhs = sp.lambdify((z, G), rhs, 'numpy', cse=True)
f_jac = sp.lambdify((z, G), Jac, 'numpy', cse=True)
f_K = sp.lambdify((z, G), K, 'numpy', cse=True)
f_phys = sp.lambdify((z,), [X, Y, Zv, pX, pY, pZ, r], 'numpy', cse=True)


def gam(h):
    return 2 / h - h**2


def ode(s, y, g):
    zz = y[:8]
    Phi = y[8:].reshape(8, 8)
    J = np.array(f_jac(zz, g), dtype=float)
    return np.concatenate([np.array(f_rhs(zz, g), dtype=float), (J @ Phi).ravel()])


def monodromy(h, rtol=1e-13):
    g = gam(h)
    y0 = np.zeros(8); y0[0] = np.sqrt(h)
    Y0 = np.concatenate([y0, np.eye(8).ravel()])
    # vertical orbit: u1 oscillates sqrt(h) -> -sqrt(h); event w1 = 0 going up (u1 at min)
    ev = lambda s, y, g: y[4]
    ev.direction = 1
    ev.terminal = True
    sol = solve_ivp(ode, [0, 50], Y0, args=(g,), method='DOP853', rtol=rtol, atol=1e-14,
                    events=ev, dense_output=False)
    s_end = sol.t_events[0][-1]
    yend = sol.y_events[0][-1]
    Phi = yend[8:].reshape(8, 8)
    return -Phi, s_end, yend[:8]


def indices(h):
    M, s, ye = monodromy(h)
    ev = np.linalg.eigvals(M)
    half = np.sort(np.real((ev + 1 / ev) / 2))
    # four trivial ones near 1; transverse two pairs; pick distinct values away from 1
    vals = sorted(set(np.round(half, 9)))
    nontriv = [v for v in half if abs(v - 1) > 1e-5]
    nontriv = sorted(nontriv)
    sig = np.mean(nontriv[:2]); tau = np.mean(nontriv[2:])
    return sig, tau, half


if __name__ == '__main__':
    for h in [0.4145, 0.42534321810435, 0.4355]:
        s, t, half = indices(h)
        print(h, s, t, half)
