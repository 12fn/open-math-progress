import numpy as np, sys
from shoot import start, run, solve, norm_at
from hillks import monodromy5
cases = [('sigma', 1, 3, 0.6912787016, 'C1'), ('tau', 1, 6, 1.3096283451, 'C3'), ('sigma', 3, 8, 0.7210175174, 'P3')]
for lab, p, q, hs, target in cases:
    F, M = monodromy5(hs); S = (M+np.linalg.inv(M))/2; P = S[np.ix_([0, 3], [0, 3])]
    ev = np.sort(np.linalg.eigvals(P).real); lam = ev[0] if lab == 'sigma' else ev[1]
    k = (lam-M[0, 0])/M[0, 3]; kap = np.sqrt(hs/2)
    d = q if q % 2 else q//2
    for beta in (2e-3, 1e-3):
        x, Fres, kind = solve(hs, k/kap*beta, beta, d, target)
        Y0, G = start(x[0], beta, x[1])
        hits, segs = run(Y0, G, 2*q*1)   # 2q transfers = full orbit
        last = hits[-1][1]
        kinds = [norm_at(Y)[0] for _, Y in hits]
        # closure modulo phase: compare normalized b,c at final P with start
        kd, bn, cn = norm_at(last); clo = max(abs(bn-Y0[2]-1j*Y0[3]), abs(cn-Y0[6]-1j*Y0[7]))
        # positions over the orbit
        pts = []; rmin = 1e9
        for sol in segs:
            ss = np.linspace(sol.t[0], sol.t[-1], 400)
            for s in ss:
                if s > hits[-1][0]: break
                Y = sol.sol(s); a = Y[0]+1j*Y[1]; b = Y[2]+1j*Y[3]
                xy = 2*np.conj(a)*b; z = abs(a)**2-abs(b)**2; r = abs(a)**2+abs(b)**2
                rmin = min(rmin, r); pts.append((xy.real, xy.imag, z))
        pts = np.array(pts); sv = np.linalg.svd(pts-pts.mean(0), compute_uv=False)
        # Z-invariance of trace (half-turn about vertical): distance from each rotated point to trace
        rot = pts*np.array([-1, -1, 1])
        from scipy.spatial import cKDTree
        dZ = cKDTree(pts).query(rot)[0].max()
        print(f'{lab} {p}/{q} target {target} beta={beta}: h={x[0]:.10f} (h*={hs:.10f}, shift {x[0]-hs:.2e}), Ic={x[1]:.4e} (lin guess {k/kap*beta:.4e}), resid={np.abs(Fres).max():.1e}, end kind {kind}')
        print(f'    hit kinds over 2q transfers: {"".join(kinds)}; closure err {clo:.1e}; min r {rmin:.2e}; '
              f'position singular values {sv[0]:.2e},{sv[1]:.2e},{sv[2]:.2e}; max Z-trace mismatch {dZ:.2e} (scale {np.abs(pts[:,:2]).max():.2e})')
        # check symmetry at the shot end and at the quarter/half points
        for j in (d,):
            kd, bn, cn = norm_at(hits[j-1][1]); print(f'    hit {j} ({kd}): b_n={bn:.3e}, c_n={cn:.3e}')
