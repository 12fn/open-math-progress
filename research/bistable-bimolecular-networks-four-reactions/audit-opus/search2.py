#!/usr/bin/env python3
"""Opus audit: independent random-rate search for two asymptotically stable
nonnegative equilibria in two-species bimolecular 4-reaction rank-2 networks.

Written from the problem statement only (does not import or read the sweep code).
Interior equilibria: flux j = k*z^s must lie in ker N (2-dim). Parametrize the
positive kernel cone by t in (0,1) between its extremal rays; the toric
condition reduces to a scalar equation c.ln w(t) = c.ln k with c the left null
vector of [S|1]. Boundary: origin (if no 0-source) and points on invariant axes.
Stability: Routh-Hurwitz (2x2: tr<0, det>0); hyperbolic only; nonhyperbolic flagged.
Usage: search.py NSAMPLES SEED [lo hi]
"""
import sys, itertools, json
import numpy as np

CPX = {'0': (0, 0), 'X': (1, 0), 'Y': (0, 1), 'A': (2, 0), 'M': (1, 1), 'B': (0, 2)}
NAMES = list(CPX)
ARROWS = [a + b for a in NAMES for b in NAMES if a != b]

def vec(e):
    s, t = CPX[e[0]], CPX[e[1]]
    return (t[0] - s[0], t[1] - s[1])

def networks():
    for net in itertools.combinations(ARROWS, 4):
        N = np.array([vec(e) for e in net], float).T
        if np.linalg.matrix_rank(N) == 2:
            yield net

def field_terms(net):
    S = np.array([CPX[e[0]] for e in net], float)  # 4x2 exponents
    V = np.array([vec(e) for e in net], float)     # 4x2 vectors
    return S, V

def cone_rays(B):
    # B: 4x2 kernel basis. return extremal rays (r1, r2) of {B a >= 0} with interior, or None
    cands = []
    for b in B:
        if np.allclose(b, 0):
            continue
        for sgn in (1, -1):
            a = sgn * np.array([-b[1], b[0]])
            cands.append(a / np.linalg.norm(a))
    good = [a for a in cands if np.all(B @ a >= -1e-12)]
    if not good:
        return None
    angs = sorted({round(float(np.arctan2(a[1], a[0])), 12) for a in good})
    # find pair whose midpoint is strictly positive
    best = None
    for a1, a2 in itertools.combinations(angs, 2):
        for lo, hi in ((a1, a2), (a2, a1 + 2 * np.pi)):
            if hi - lo >= np.pi - 1e-12:
                continue
            m = (lo + hi) / 2
            if np.all(B @ np.array([np.cos(m), np.sin(m)]) > 1e-12):
                best = (lo, hi)
    if best is None:
        return None
    r1 = B @ np.array([np.cos(best[0]), np.sin(best[0])])
    r2 = B @ np.array([np.cos(best[1]), np.sin(best[1])])
    r1[np.abs(r1) < 1e-12] = 0
    r2[np.abs(r2) < 1e-12] = 0
    return r1, r2

def jac(S, V, k, z):
    # z: (n,2); returns (n,2,2)
    mon = k * np.prod(z[:, None, :] ** S[None], axis=2)  # n x 4
    J = np.zeros((z.shape[0], 2, 2))
    for i in range(4):
        for c in range(2):
            J[:, :, c] += (mon[:, i] * S[i, c] / z[:, c])[:, None] * V[i][None, :]
    return J, mon

def classify(tr, det, scale):
    # returns 1 stable(hyperbolic), 0 unstable, -1 uncertain
    eps = 1e-9 * scale
    st = (tr < -eps) & (det > eps * scale)
    un = (det < -eps * scale) | (tr > eps)
    out = np.full(tr.shape, -1)
    out[st] = 1
    out[un & ~st] = 0
    return out

def classify2(tr, trs, de, des, TOL=1e-10):
    st = (tr < -TOL * trs) & (de > TOL * des)
    un = (de < -TOL * des) | (tr > TOL * trs)
    out = np.full(tr.shape, -1)
    out[st] = 1
    out[un & ~st] = 0
    return out

def analyze(net, ns, rng):
    S, V = field_terms(net)
    N = V.T
    logk = rng.uniform(-3, 3, size=(ns, 4)) * np.log(10)
    k = np.exp(logk)
    n_as = np.zeros(ns, int)
    n_unc = np.zeros(ns, int)
    kinds = [[] for _ in range(ns)]
    # ---- origin
    if not any(e[0] == '0' for e in net):
        L = np.zeros((ns, 2, 2))
        for i, e in enumerate(net):
            if sum(CPX[e[0]]) == 1:
                c = CPX[e[0]].index(1)
                L[:, :, c] += k[:, i][:, None] * V[i][None, :]
        tr = L[:, 0, 0] + L[:, 1, 1]
        de = L[:, 0, 0] * L[:, 1, 1] - L[:, 0, 1] * L[:, 1, 0]
        cl = classify2(tr, np.abs(L[:,0,0])+np.abs(L[:,1,1]), de, np.abs(L[:,0,0]*L[:,1,1])+np.abs(L[:,0,1]*L[:,1,0]))
        for s in range(ns):
            if cl[s] == 1:
                n_as[s] += 1; kinds[s].append('O')
            elif cl[s] == -1:
                n_unc[s] += 1; kinds[s].append('O?')
    # ---- axes
    for ax in (0, 1):  # ax=0: y=0 axis (x>0); ax=1: x=0 axis
        other = 1 - ax
        # sources with zero exponent in 'other' species
        idx = [i for i, e in enumerate(net) if CPX[e[0]][other] == 0]
        if any(V[i][other] != 0 for i in idx):
            continue  # axis not invariant -> no nonzero equilibrium on it
        # h(u) = sum_{i in idx} k_i u^{s_i[ax]} V_i[ax]
        for s in range(ns):
            coef = np.zeros(3)
            for i in idx:
                coef[int(S[i][ax])] += k[s, i] * V[i][ax]
            if np.allclose(coef, 0):
                continue  # whole axis of equilibria or none -> not isolated
            roots = np.roots(coef[::-1]) if np.any(coef[1:] != 0) else []
            for r in roots:
                if abs(r.imag) > 1e-12 or r.real <= 1e-12:
                    continue
                u = r.real
                z = np.zeros(2); z[ax] = u
                # Jacobian eigenvalues: d h/du and transverse growth
                dh = coef[1] + 2 * coef[2] * u
                # transverse: d/d(other) of F_other at z, from sources with exponent 1 in other
                tg = 0.0
                for i, e in enumerate(net):
                    se = CPX[e[0]]
                    if se[other] == 1:
                        tg += k[s, i] * u ** se[ax] * V[i][other]
                sc = max(abs(dh), abs(tg), 1e-300)
                scale = max(np.abs(coef).max(), 1e-300) * (1 + u)
                dsc = abs(coef[1]) + 2 * abs(coef[2]) * u
                tsc = 0.0
                for i, e in enumerate(net):
                    se = CPX[e[0]]
                    if se[other] == 1:
                        tsc += abs(k[s, i] * u ** se[ax] * V[i][other])
                TOL = 1e-10
                if dh < -TOL * dsc and tg < -TOL * tsc:
                    n_as[s] += 1; kinds[s].append('ax%d' % ax)
                elif dh > TOL * dsc or tg > TOL * tsc:
                    pass
                else:
                    n_unc[s] += 1; kinds[s].append('ax%d?' % ax)
    # ---- interior
    nint_flag = 'none'
    u_, sv, vt = np.linalg.svd(N)
    B = vt[2:].T  # 4x2 kernel basis
    rays = cone_rays(B)
    S1 = np.hstack([S, np.ones((4, 1))])
    rk = np.linalg.matrix_rank(S1)
    if rays is not None and rk == 3:
        nint_flag = 'scan'
        cvec = np.linalg.svd(S1.T)[2][-1]  # c with c^T S1 = 0
        r1, r2 = rays
        uu = np.linspace(-40, 40, 8001)
        t = 1 / (1 + np.exp(-uu)); omt = 1 / (1 + np.exp(uu))
        W = omt[:, None] * r1[None] + t[:, None] * r2[None]
        if np.any(W <= 0):
            W = np.maximum(W, 1e-300)
        g = np.log(W) @ cvec
        C = logk @ cvec
        roots_per = [[] for _ in range(ns)]
        d = g[None, :] - C[:, None]  # ns x G
        sgn = np.sign(d)
        ch = np.nonzero(sgn[:, :-1] * sgn[:, 1:] <= 0)
        for s_, j in zip(*ch):
            if d[s_, j] == 0 and j > 0:
                continue
            # bisection in u
            a, b = uu[j], uu[j + 1]
            fa = d[s_, j]
            for _ in range(60):
                m = 0.5 * (a + b)
                tm = 1 / (1 + np.exp(-m)); om = 1 / (1 + np.exp(m))
                fm = np.log(np.maximum(om * r1 + tm * r2, 1e-300)) @ cvec - C[s_]
                if (fm > 0) == (fa > 0):
                    a, fa = m, fm
                else:
                    b = m
            roots_per[s_].append(0.5 * (a + b))
        for s in range(ns):
            if not roots_per[s]:
                continue
            zs = []
            for m in roots_per[s]:
                tm = 1 / (1 + np.exp(-m)); om = 1 / (1 + np.exp(m))
                w = om * r1 + tm * r2
                rhs = np.log(w) - logk[s]
                sol = np.linalg.lstsq(S1, rhs, rcond=None)[0]
                zs.append(np.exp(sol[:2]))
            zs = np.array(zs)
            # dedupe
            keep = []
            for zz in zs:
                if not any(np.allclose(zz, q, rtol=1e-6) for q in keep):
                    keep.append(zz)
            zs = np.array(keep)
            J, mon = jac(S, V, k[s], zs)
            Fz = mon @ V
            sc = mon.sum(axis=1)
            tr = J[:, 0, 0] + J[:, 1, 1]
            de = J[:, 0, 0] * J[:, 1, 1] - J[:, 0, 1] * J[:, 1, 0]
            jsc = np.abs(J).max(axis=(1, 2))
            for q in range(len(zs)):
                if np.abs(Fz[q]).max() > 1e-6 * sc[q]:
                    kinds[s].append('resid'); continue
                c_ = classify2(np.array([tr[q]]), np.array([abs(J[q,0,0])+abs(J[q,1,1])]), np.array([de[q]]), np.array([abs(J[q,0,0]*J[q,1,1])+abs(J[q,0,1]*J[q,1,0])]))[0]
                if c_ == 1:
                    n_as[s] += 1; kinds[s].append('I')
                elif c_ == -1:
                    n_unc[s] += 1; kinds[s].append('I?')
    elif rays is not None:
        nint_flag = 'rankdef'  # [S|1] rank<3: positive equilibria non-isolated or absent
    res = {'net': ''.join(net), 'interior': nint_flag}
    hit = np.nonzero(n_as >= 2)[0]
    maybe = np.nonzero((n_as + n_unc >= 2) & (n_as < 2))[0]
    res['hits'] = int(len(hit))
    res['maybe'] = int(len(maybe))
    if len(hit):
        res['hit_kinds'] = sorted({'+'.join(sorted(kinds[s])) for s in hit})
        res['hit_rates'] = k[hit[0]].tolist()
    if len(maybe):
        res['maybe_kinds'] = sorted({'+'.join(sorted(kinds[s])) for s in maybe})[:5]
        res['maybe_rates'] = [k[s].tolist() for s in maybe[:3]]
    return res

if __name__ == '__main__':
    ns = int(sys.argv[1]); seed = int(sys.argv[2])
    nets = list(networks())
    if len(sys.argv) > 5:
        want = set(open(sys.argv[5]).read().split())
        nets = [n for n in nets if ''.join(n) in want]
    lo = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    hi = int(sys.argv[4]) if len(sys.argv) > 4 else len(nets)
    rng = np.random.default_rng(seed)
    for net in nets[lo:hi]:
        r = analyze(net, ns, rng)
        if r['hits'] or r['maybe']:
            print(json.dumps(r), flush=True)
    print('DONE', lo, hi, len(nets), file=sys.stderr)
