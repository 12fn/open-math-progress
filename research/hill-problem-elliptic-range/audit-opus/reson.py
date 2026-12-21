import numpy as np
from scipy.optimize import brentq
from hillks import monodromy5, tests, monodromy_fd
def idx(h):
    F, M = monodromy5(h); t = tests(h, F, M); s = np.sqrt(t['Delta']+0j)
    return (t['a1']-s)/2, (t['a1']+s)/2, t, F, M
def u(h, lab):
    l = idx(h)[0 if lab == 'sigma' else 1].real
    return np.arccos(l)/(2*np.pi)
for h in (4, 6, 10):
    try:
        F, M = monodromy5(h); t = tests(h, F, M); print('large h', h, 'Delta', t['Delta'], 'a1', t['a1'], 'P1', t['P1'], 'Pm1', t['Pm1'])
    except Exception as e: print(h, e)
cases = [('sigma', 1, 3, (0.45, 0.70)), ('sigma', 2, 5, (0.45, 0.755)), ('sigma', 3, 8, (0.45, 0.755)),
         ('tau', 1, 6, (1.2845, 1.3180)), ('sigma', 2, 5, (1.3090, 1.3180)), ('tau', 1, 4, (1.2845, 1.3183))]
for lab, p, q, (lo, hi) in cases:
    f = lambda h: u(h, lab)-p/q
    hs = np.linspace(lo, hi, 60); vals = [f(h) for h in hs]
    roots = [brentq(f, hs[i], hs[i+1], xtol=1e-13) for i in range(59) if np.sign(vals[i]) != np.sign(vals[i+1])]
    for hr in roots:
        s, tt, t, F, M = idx(hr)
        comp = tt if lab == 'sigma' else s
        dh = 1e-5; du = (u(hr+dh, lab)-u(hr-dh, lab))/(2*dh)
        eps = hr**1.5/np.sqrt(2); kap = np.sqrt(hr/2)
        lam = s.real if lab == 'sigma' else tt.real
        k = (lam-M[0, 0])/M[0, 3]
        if abs(comp.imag) < 1e-12 and abs(comp.real) < 1:
            w = np.arccos(comp.real)/(2*np.pi); compinfo = f'elliptic w={w:.6f}, q*w={q*w:.6f}'
        else:
            compinfo = f'companion index {comp:.6f} (no root of unity)'
        tv = {kk: vv for kk, vv in t.items() if kk not in ('a1', 'a0', 'off', 'minusdiff')}
        print(f'{lab} p/q={p}/{q}: h*={hr:.10f} du/dh={du:.5f} slope k(P,plus)={k:.5f} vs 2eps={2*eps:.5f}; {compinfo}')
        print('    min |test| =', min(abs(v) for v in tv.values()), ' tests:', {kk: f'{vv:.3e}' for kk, vv in tv.items()})
        F2, M2 = monodromy_fd(hr); print('    FD-vs-(5) |M| diff', np.abs(M2-M).max())
