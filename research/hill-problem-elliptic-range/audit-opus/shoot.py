"""Nonlinear reversible shooting for a resonant family member, independent of the
proof's IFT bookkeeping. Start at a P1 point (b real, c imaginary, a>0 real),
shoot d transfers and impose the target reverser at the d-th section hit."""
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from hillks import rhs, g, monodromy5

def start(h, beta, Ic, rev='R1'):
    G = g(h)
    def Kof(a):
        if rev == 'R1':
            b = beta+0j; c = 1j*Ic
        else:
            b = 1j*beta; c = Ic+0j
        Iv = -(np.conj(b)*c).imag/a; v = 1j*Iv
        r = a*a+abs(b)**2; x = (2*a*b).real
        ell = (np.conj(b)*c-a*v).imag
        K = 0.5*(abs(v)**2+abs(c)**2)-1+0.5*G*r+0.5*r*(r*r-3*x*x)-r*ell
        return K, b, c, v
    a = brentq(lambda a: Kof(a)[0], 0.5*np.sqrt(h), 1.5*np.sqrt(h), xtol=1e-15)
    _, b, c, v = Kof(a)
    return np.array([a, 0, b.real, b.imag, v.real, v.imag, c.real, c.imag]), g(h)

def ev(s, Y, G): return Y[0]*Y[4]+Y[1]*Y[5]  # Re(conj(a) v)
def run(Y0, G, nhits, extra=0.0):
    hits = []; s0 = 0.0; Y = Y0.copy(); seg = []
    while len(hits) < nhits:
        sol = solve_ivp(rhs, (s0, s0+50), Y, args=(G,), method='DOP853', rtol=1e-12,
                        atol=1e-14, events=ev, dense_output=True)
        te = [t for t in sol.t_events[0] if t > s0+1e-6]
        seg.append(sol)
        if not te: raise RuntimeError('no hit')
        for t in te:
            if len(hits) < nhits: hits.append((t, sol.sol(t)))
        s0 = hits[-1][0]; Y = hits[-1][1]
        if len(hits) >= nhits: break
    return hits, seg

def norm_at(Y):
    a = Y[0]+1j*Y[1]; b = Y[2]+1j*Y[3]; v = Y[4]+1j*Y[5]; c = Y[6]+1j*Y[7]
    if abs(a) > abs(v)*0.5 and abs(a) > 0.1:   # P-type hit (apex)
        e = np.conj(a)/abs(a); kind = 'P'
    else:
        e = -np.conj(v)/abs(v); kind = 'C'
    return kind, e*b, e*c

def resid(h, Ic, beta, d, target):
    Y0, G = start(h, beta, Ic)
    hits, _ = run(Y0, G, d)
    kind, bn, cn = norm_at(hits[-1][1])
    if target == 'C1': r = (bn.real, cn.imag)
    elif target == 'C3': r = (bn.imag, cn.real)
    elif target == 'P3': r = (bn.real, cn.imag)
    elif target == 'P1': r = (bn.imag, cn.real)
    return np.array(r)/beta, kind

def solve(h0, Ic0, beta, d, target, it=12):
    x = np.array([h0, Ic0])
    for _ in range(it):
        F, kind = resid(x[0], x[1], beta, d, target)
        J = np.zeros((2, 2)); dx = [1e-7, 1e-7*max(1, abs(beta))]
        for j in range(2):
            xp = x.copy(); xp[j] += dx[j]
            J[:, j] = (resid(xp[0], xp[1], beta, d, target)[0]-F)/dx[j]
        step = np.linalg.solve(J, -F); x = x+step
        if np.abs(step).max() < 1e-12: break
    F, kind = resid(x[0], x[1], beta, d, target)
    return x, F, kind
