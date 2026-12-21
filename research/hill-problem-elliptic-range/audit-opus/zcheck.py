import numpy as np
from shoot import start, run, norm_at
cases = [('sigma 1/3', 3, 0.6912770696, 1.2211e-03), ('tau 1/6', 6, 1.3096267753, -1.4323e-03), ('sigma 3/8', 8, 0.7210157955, 1.1273e-03)]
for nm, q, h, Ic in cases:
    Y0, G = start(h, 1e-3, Ic); hits, segs = run(Y0, G, 2*q)
    S = hits[-1][0]
    sol_all = segs
    def pos(s):
        for sol in sol_all:
            if sol.t[0] <= s <= sol.t[-1]:
                Y = sol.sol(s); a = Y[0]+1j*Y[1]; b = Y[2]+1j*Y[3]
                return np.array([*(lambda w: (w.real, w.imag))(2*np.conj(a)*b), abs(a)**2-abs(b)**2])
    P = [2*np.conj(Y[0]+1j*Y[1])*(Y[2]+1j*Y[3]) for (s, Y) in [(0, Y0)]+hits if norm_at(Y)[0] == 'P']
    P = np.array(P[:q])
    negclosed = max(min(abs(-p-qq) for qq in P) for p in P)
    ss = np.linspace(0, S/2, 2000)
    zshift = max(np.abs(pos(s)*np.array([-1, -1, 1])-pos(s+S/2)).max() for s in ss)
    print(f'{nm}: P-hit horizontal positions |.|={np.abs(P).round(6)}; max dist of -P to set {negclosed:.2e}; '
          f'max |Z gamma(s) - gamma(s+T/2)| = {zshift:.2e} (horizontal scale {np.abs(P).max():.1e})')
