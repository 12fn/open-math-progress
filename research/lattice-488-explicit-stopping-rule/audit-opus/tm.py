# Independent audit transfer matrix for hard-core on 4-8-8 (port construction), cylinder circumference w.
# Reduced 2^w x 2^w matrix N = W * D^{(x)w}; b_w = log rho(N).
import itertools, sys, math
import numpy as np
from fractions import Fraction

def Wmat(w, lam):
    n = 1 << w
    idx = np.arange(n)
    bits = ((idx[:, None] >> np.arange(w)) & 1)  # n x w
    W = np.ones((n, n))
    for j in range(w):
        fj = np.outer(bits[:, j], bits[:, j])               # free_j = a_j c_j
        jn = (j + 1) % w
        fn = np.outer(bits[:, jn], bits[:, jn])
        W *= 1 + lam * fj + lam * fn
    return W

def Dkron(w, lam):
    D = np.array([[0.0, lam], [lam, 1.0]])  # index 0: bit 0, 1: bit 1
    M = np.array([[1.0]])
    for j in range(w):
        M = np.kron(D, M)   # bit j most significant after loop? ensure consistent ordering below
    return M

def Dkron_ordered(w, lam):
    n = 1 << w
    idx = np.arange(n)
    bits = ((idx[:, None] >> np.arange(w)) & 1)
    D = np.array([[0.0, lam], [lam, 1.0]])
    M = np.ones((n, n))
    for j in range(w):
        M *= D[bits[:, j][:, None], bits[:, j][None, :]]
    return M

def bw(w, lam):
    N = Wmat(w, lam) @ Dkron_ordered(w, lam)
    ev = np.linalg.eigvals(N)
    return math.log(max(abs(ev)))

def Z_formula(w, m, lam):
    W = Wmat(w, lam); D = Dkron_ordered(w, lam)
    n = 1 << w
    v = W[n - 1, :].copy()
    for _ in range(m):
        v = (v @ D) @ W
    return v[n - 1]

def Z_brute(w, m, lam):
    # vertices: ports (col, level, dir) dir in E,W,N,S ; N exists if level<m, S if level>0
    V = []
    for c in range(w):
        for l in range(m + 1):
            for d in 'EW' + ('N' if l < m else '') + ('S' if l > 0 else ''):
                V.append((c, l, d))
    ix = {v: i for i, v in enumerate(V)}
    adj = [0] * len(V)
    def add(a, b):
        i, j = ix[a], ix[b]; adj[i] |= 1 << j; adj[j] |= 1 << i
    for c in range(w):
        for l in range(m + 1):
            add((c, l, 'E'), ((c + 1) % w, l, 'W'))
            if l < m: add((c, l, 'N'), (c, l + 1, 'S'))
            for h in 'EW':
                for vv in 'NS':
                    if (c, l, vv) in ix: add((c, l, h), (c, l, vv))
    n = len(V)
    from functools import lru_cache
    @lru_cache(None)
    def Z(mask):
        if mask == 0: return Fraction(1)
        i = (mask & -mask).bit_length() - 1
        rest = mask & ~(1 << i)
        return Z(rest) + Fraction(lam) * Z(rest & ~adj[i])
    return Z((1 << n) - 1), n

if __name__ == '__main__':
    if sys.argv[1] == 'brute':
        for (w, m) in [(4, 1), (4, 2), (5, 1), (6, 1)]:
            for lam in [Fraction(1), Fraction(3, 2), Fraction(4)]:
                zb, nv = Z_brute(w, m, lam)
                zf = Z_formula(w, m, float(lam))
                print(w, m, lam, nv, float(zb), zf, abs(float(zb) / zf - 1))
    else:
        lams = [float(Fraction(x)) for x in sys.argv[2:]]
        wmax = int(sys.argv[1])
        for lam in lams:
            b = {w: bw(w, lam) for w in range(4, wmax + 1, 2)}
            print('lambda', lam)
            Ls, Us = [], []
            for w in range(4, wmax - 1, 2):
                L = (b[w + 2] - b[w]) / 8; U = b[w + 2] / (4 * (w + 2))
                bound = (43 / 64) ** (w / 2)
                Ls.append(L); Us.append(U)
                print(f' w={w:2d} b_w={b[w]:.15f} L={L:.15f} U={U:.15f} U-L={U-L:.3e} bound={bound:.3e} ratio={(U-L)/bound:.3e}' + (f' 6^(1-w)={6.0**(1-w):.3e}' if lam <= 1 else ''))
            print(' maxL', max(Ls), 'minU', min(Us), 'ok' if max(Ls) <= min(Us) else 'VIOLATION')
            if lam == 1.0:
                P = math.log(1.5495601013357694)
                print(' base P', P, 'all L<=P<=U:', all(l <= P + 1e-15 for l in Ls) and all(u >= P - 1e-15 for u in Us))
                for w in range(4, wmax + 1, 2): print('  delta_w', w, b[w] - 4 * w * P)
