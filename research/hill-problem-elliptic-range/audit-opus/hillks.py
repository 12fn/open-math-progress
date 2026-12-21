"""Independent KS model of the vertical collision orbit of Hill's lunar problem.
Nonlinear regularized flow (eq. (3), verified against Hamilton's equations of K
in ks_check.py). Monodromy by central finite differences of the NONLINEAR flow,
plus an independent integration of the scaled transfer equation (5)."""
import numpy as np
from scipy.integrate import solve_ivp, quad

def g(h): return 2.0/h - h*h

def rhs(s, Y, G):
    a = Y[0]+1j*Y[1]; b = Y[2]+1j*Y[3]; v = Y[4]+1j*Y[5]; c = Y[6]+1j*Y[7]
    r = abs(a)**2+abs(b)**2
    w = 2*np.conj(a)*b; x = w.real
    ell = (np.conj(b)*c-np.conj(a)*v).imag
    D0 = G+3*r*r-3*x*x-2*ell
    ap = v; bp = c-2j*r*b
    vp = -D0*a+6*r*x*b; cp = -D0*b+6*r*x*a-2j*r*c
    return [ap.real, ap.imag, bp.real, bp.imag, vp.real, vp.imag, cp.real, cp.imag]

def Dphi(phi, h):
    m = np.cos(phi); return np.sqrt(2/h+h*h*(m*m+m**4))

def stimes(h):
    sh = quad(lambda p: 1/Dphi(p, h), 0, np.pi/2, epsabs=1e-14, epsrel=1e-14)[0]
    return sh, 2*sh

def flow(Y0, s1, G, rtol=1e-12):
    sol = solve_ivp(rhs, (0, s1), Y0, args=(G,), method='DOP853', rtol=rtol, atol=1e-14)
    return sol.y[:, -1]

def monodromy_fd(h, delta=1e-6):
    """Return F (P->C) and M (P->P, with phase -1) in X=(Re b, Im b, k Re c, k Im c)."""
    G = g(h); sh, sf = stimes(h); kap = np.sqrt(h/2)
    base = np.array([np.sqrt(h), 0, 0, 0, 0, 0, 0, 0.0])
    S = np.diag([1, 1, kap, kap]); Si = np.diag([1, 1, 1/kap, 1/kap])
    idx = [2, 3, 6, 7]
    Fm = np.zeros((4, 4)); Mm = np.zeros((4, 4))
    for col, k in enumerate(idx):
        cols = []
        for sgn in (1, -1):
            Y0 = base.copy(); Y0[k] += sgn*delta
            sol = solve_ivp(rhs, (0, sf), Y0, args=(G,), method='DOP853',
                            rtol=1e-12, atol=1e-15, dense_output=True)
            cols.append((sol.sol(sh)[idx], sol.sol(sf)[idx]))
        Fm[:, col] = (cols[0][0]-cols[1][0])/(2*delta)
        Mm[:, col] = -(cols[0][1]-cols[1][1])/(2*delta)
    return S@Fm@Si, S@Mm@Si

def transfer5(eps, phi1):
    L = np.array([[0, -1], [1, 0.]]); I = np.eye(2)
    def f(phi, y):
        m = np.cos(phi); fm = m*m+m**4
        D1 = I+m**4*np.diag([9, -3.])
        A = np.block([[-2*eps*m*m*L, I], [-I+eps**2*D1, -2*eps*m*m*L]])/np.sqrt(1+eps**2*fm)
        return (A@y.reshape(4, 4)).ravel()
    sol = solve_ivp(f, (0, phi1), np.eye(4).ravel(), method='DOP853', rtol=1e-13, atol=1e-15)
    return sol.y[:, -1].reshape(4, 4)

def monodromy5(h):
    eps = h**1.5/np.sqrt(2)
    F = transfer5(eps, np.pi/2); M = -transfer5(eps, np.pi)
    return F, M

def blocks(U):
    S = (U+np.linalg.inv(U))/2
    P = S[np.ix_([0, 3], [0, 3])]; Mn = S[np.ix_([1, 2], [1, 2])]
    off = np.abs(S[np.ix_([0, 3], [1, 2])]).max()
    return S, P, Mn, off

def tests(h, F, M):
    eps = h**1.5/np.sqrt(2)
    N = F@M@np.linalg.inv(F)
    S, P, Mn, off = blocks(M)
    a1 = np.trace(P); a0 = np.linalg.det(P)
    Pp = lambda X: X*X-a1*X+a0
    out = dict(a1=a1, a0=a0, Delta=a1*a1-4*a0, P1=Pp(1), Pm1=Pp(-1), off=off,
               minusdiff=abs(np.trace(Mn)-a1)+abs(np.linalg.det(Mn)-a0))
    for nm, U in (('M', M), ('N', N)):
        for (i, j) in ((0, 3), (1, 2)):
            out[f'{nm}{i}{j}'] = U[i, j]
            ts = (2*eps, -2*eps) if nm == 'M' else (0.0,)
            for t in ts:
                out[f'{nm}{i}{j}slope{t:+.3g}'.replace(f'{t:+.3g}', '+2e' if t > 0 else ('-2e' if t < 0 else '0'))] = Pp(U[i, i]+t*U[i, j])
    return out
