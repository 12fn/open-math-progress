"""Independent audit model: standard KS regularization of spatial Hill, derived by sympy.
Physical (z, x, y) = KS (X1, X2, X3), so the vertical axis is the KS-privileged axis.
H = |p|^2/2 - 1/r + y px - x py + (r^2 - 3x^2)/2, Gamma = -2H, K = r (H + Gamma/2), dt/ds = r.
"""
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

u = sp.symbols('u1:5', real=True)
w = sp.symbols('w1:5', real=True)
G = sp.symbols('Gam', real=True)
u1, u2, u3, u4 = u
Lm = sp.Matrix([[u1, -u2, -u3, u4], [u2, u1, -u4, -u3], [u3, u4, u1, u2], [u4, -u3, u2, -u1]])
Xv = Lm * sp.Matrix(u)
X1, X2, X3 = Xv[0], Xv[1], Xv[2]  # z, x, y
assert sp.expand(Xv[3]) == 0
r = sum(t**2 for t in u)
Lw = Lm * sp.Matrix(w)          # = 2 r (pz, px, py, *)
# r*(y px - x py) = (y Lw_x - x Lw_y)/2
K = sum(t**2 for t in w) / 8 - 1 + (X3 * Lw[1] - X2 * Lw[2]) / 2 + r * (sp.Rational(1, 2) * (r**2 - 3 * X2**2) + G / 2)
K = sp.expand(K)
state = list(u) + list(w)
f = [sp.diff(K, wi) for wi in w] + [-sp.diff(K, ui) for ui in u]
Jf = sp.Matrix(f).jacobian(state)
fG = sp.Matrix(f).diff(G)
_f = sp.lambdify((state, G), f, 'numpy')
_J = sp.lambdify((state, G), Jf, 'numpy')
_fG = sp.lambdify((state, G), list(fG), 'numpy')
_K = sp.lambdify((state, G), K, 'numpy')
_phys = sp.lambdify((state,), [X2, X3, X1, Lw[1] / (2 * r), Lw[2] / (2 * r), Lw[0] / (2 * r), r, Lw[3]], 'numpy')
_bil = sp.lambdify((state,), Lw[3], 'numpy')


def rhs(s, y, g):
    return np.array(_f(y, g), dtype=float)


def rhs_var(s, Y, g):
    y = Y[:8]
    P = Y[8:72].reshape(8, 8)
    Pg = Y[72:80]
    J = np.array(_J(y, g), dtype=float)
    return np.concatenate([rhs(s, y, g), (J @ P).ravel(), J @ Pg + np.array(_fG(y, g), dtype=float)])


def phys(y):
    """(x, y, z, px, py, pz, r, bilinear)"""
    return np.array(_phys(y), dtype=float)


def to_ks(x, yy, z, px, py, pz):
    """Choose a KS preimage of physical point (z,x,y)=(X1,X2,X3) and w = 2 L^T p."""
    rr = np.sqrt(x * x + yy * yy + z * z)
    # standard: if X1>=0: u1 = sqrt((r+X1)/2), u4=0, u2 = X2/(2u1), u3 = X3/(2u1)
    if z >= 0:
        a = np.sqrt((rr + z) / 2)
        uu = np.array([a, x / (2 * a), yy / (2 * a), 0.0])
    else:
        b = np.sqrt((rr - z) / 2)  # use u2 large: X1=u1^2-u2^2-u3^2+u4^2
        # set u1=0,u3=0? choose u2=b, then X2=2(u1u2-u3u4)=..., pick u4 for X3
        # X2 = 2(u1 u2 - u3 u4), X3 = 2(u1 u3 + u2 u4); with u1=u3=0: X2=0. Instead u4=b.
        # u1=u2=0 ... use u4=b, u1=0: X1=-u2^2-u3^2+b^2 ; simpler: solve numerically below
        uu = None
    if uu is None:
        from scipy.optimize import fsolve
        uu = np.array([0.0, 0.0, 0.0, 0.0])
        b = np.sqrt((rr - z) / 2)
        # u = (0, u2, u3, u4) with u4 = 0: X1 = -u2^2-u3^2, needs X2=-2u3u4... use u1 = small
        # direct closed form: u1 = X2/(2 b) ... take u2 = b, u4 = 0 => X2 = 2 u1 b, X3 = 2 u1 u3 ... not general
        # general: u3=0,u4: X1=u1^2-b^2+u4^2, X2 = 2u1 b, X3 = 2 b u4
        uu = np.array([x / (2 * b), b, 0.0, yy / (2 * b)])
    Lnum = np.array([[uu[0], -uu[1], -uu[2], uu[3]], [uu[1], uu[0], -uu[3], -uu[2]],
                     [uu[2], uu[3], uu[0], uu[1]], [uu[3], -uu[2], uu[1], -uu[0]]])
    chk = Lnum @ uu
    assert np.allclose(chk[:3], [z, x, yy], atol=1e-14 * max(1, rr)), (chk, z, x, yy)
    ww = 2 * Lnum.T @ np.array([pz, px, py, 0.0])
    return np.concatenate([uu, ww])


TOL = dict(method='DOP853', rtol=1e-13, atol=1e-15)


def vertical_monodromy(h):
    g = 2 / h - h * h
    y0 = np.array([np.sqrt(h), 0, 0, 0, 0, 0, 0, 0.0])
    Y0 = np.concatenate([y0, np.eye(8).ravel(), np.zeros(8)])
    # w1 returns to 0 at u1=-sqrt(h): event w1 crossing upward (w1 <0 then >0)
    ev = lambda s, Y, g: Y[4]
    ev.direction = 1
    sol = solve_ivp(rhs_var, (0, 10), Y0, args=(g,), events=ev, dense_output=False, **TOL)
    se = sol.t_events[0][0]
    Ye = sol.y_events[0][0]
    return g, se, Ye


def indices(h):
    g, se, Ye = vertical_monodromy(h)
    Phi = -Ye[8:72].reshape(8, 8)
    ev = np.linalg.eigvals(Phi)
    # Remove four eigenvalues near 1
    ev = sorted(ev, key=lambda z: abs(z - 1))
    rest = ev[4:]
    half = sorted(set(np.round([z.real for z in rest], 12)))
    return g, se, ev[:4], rest, half
