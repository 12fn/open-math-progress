"""Independent referee check of the four Werner-Wolf rows. Written from scratch;
imports nothing from the sweep folder."""
import itertools, sys
import numpy as np
import mpmath as mp
import sympy as sp

ROWS = {22: ("1.932", [-119072, 167528, -74133, 10125], 1.932428587168, 2048),
        279: ("2.556", [-128, 0, 3], 2.555772416985, 512),
        319: ("2.139", [238144, -156144, 28586, -1847, 125], 2.138892862171, 2048),
        360: ("2.326", [-4, 60, -38, 5], 2.325660809285, 1024)}
n = 4
S = list(itertools.product([0, 1], repeat=n))  # tuple s, s[i] = bit i
idx = lambda s: sum(b << i for i, b in enumerate(s))

def f_of(N):
    return np.array([(-1) ** ((N >> j) & 1) for j in range(16)])

def beta_of(f):
    b = np.zeros(16)
    for s in S:
        b[idx(s)] = sum(f[idx(j)] * (-1) ** sum(a * c for a, c in zip(j, s)) for j in S) / 16
    return b

def orbit(N):
    f = f_of(N)
    out = set()
    for perm in itertools.permutations(range(n)):
        for c in range(16):
            for chi in range(16):
                for sg in (1, -1):
                    g = 0
                    for j in S:
                        jp = [0] * n
                        for i in range(n):
                            jp[perm[i]] = j[i]
                        jj = idx(jp) ^ c
                        val = sg * f[idx(j)] * (-1) ** bin(chi & idx(j)).count("1")
                        if val == -1:
                            g |= 1 << jj
                    out.add(g)
    return out

def perm_invariant(g):
    # f(j) depends only on Hamming weight of j
    w = {}
    for j in range(16):
        b = (g >> j) & 1
        h = bin(j).count("1")
        if w.setdefault(h, b) != b:
            return False
    return True

def fourier_sq(beta):
    # |P(e^{i th})|^2 = sum_k c_k e^{i k.th}, k in {-1,0,1}^4
    c = {}
    for s in S:
        for t in S:
            k = tuple(a - b for a, b in zip(s, t))
            c[k] = c.get(k, 0) + beta[idx(s)] * beta[idx(t)]
    ks = np.array(list(c.keys()), dtype=float)
    cs = np.array(list(c.values()))
    return ks, cs

def bnb(beta, best0, tol=1e-8):
    """Branch and bound for max |P|^2 on the 4-torus with a second-order remainder
    bound; boxes processed in bounded chunks (stack). best0 = incumbent from a local search
    (a value actually attained, so pruning against it is sound)."""
    ks, cs = fourier_sq(beta)
    acs = np.abs(cs)
    l1k = np.abs(ks).sum(1)
    K2 = 0.5 * (acs * l1k ** 2).sum()
    def evalf(th):
        ph = th @ ks.T
        f = (np.cos(ph) * cs).sum(1)
        g = -(np.sin(ph) * cs) @ ks
        return f, g
    m = 16
    w = np.pi / m
    ax = (np.arange(2 * m) * 2 + 1) * w
    stack = [(np.array(list(itertools.product(ax, repeat=4))), w)]
    best = best0
    offs = np.array(list(itertools.product([-0.5, 0.5], repeat=4)))
    evals = 0
    while stack:
        C, W = stack.pop()
        f, g = evalf(C)
        evals += len(C)
        best = max(best, f.max())
        ub = f + np.abs(g).sum(1) * W + K2 * W ** 2 + 1e-12
        C = C[ub > best + tol]
        if not len(C):
            continue
        C = (C[:, None, :] + offs[None, :, :] * W).reshape(-1, 4)
        for i in range(0, len(C), 200000):
            stack.append((C[i:i + 200000], W / 2))
    return best, evals

def P(beta, z):
    return sum(beta[idx(s)] * np.prod([z[i] ** s[i] for i in range(n)]) for s in S)

def ghz_value(beta, z, dps=50):
    """Build qubit observables X_i(0)=D(1), X_i(1)=D(z_i) and the GHZ state,
    evaluate <psi|B|psi> with 16x16 matrices at dps digits."""
    mp.mp.dps = dps
    def D(zz):
        return mp.matrix([[0, mp.conj(zz)], [zz, 0]])
    def kron(A, B):
        r = mp.matrix(A.rows * B.rows, A.cols * B.cols)
        for i in range(A.rows):
            for j in range(A.cols):
                for k in range(B.rows):
                    for l in range(B.cols):
                        r[i * B.rows + k, j * B.cols + l] = A[i, j] * B[k, l]
        return r
    obs = [[D(mp.mpf(1)), D(z[i])] for i in range(n)]
    Bop = mp.matrix(16, 16)
    for s in S:
        M = obs[0][s[0]]
        for i in range(1, n):
            M = kron(M, obs[i][s[i]])
        Bop += mp.mpf(beta[idx(s)]) * M
    # check Hermitian involutions
    for i in range(n):
        for x in (0, 1):
            O = obs[i][x]
            assert mp.norm(O - O.H) < mp.mpf(10) ** (-dps + 5)
            assert mp.norm(O * O - mp.eye(2)) < mp.mpf(10) ** (-dps + 5)
    Pv = sum(mp.mpf(beta[idx(s)]) * mp.fprod([z[i] ** s[i] for i in range(n)]) for s in S)
    tau = Pv / abs(Pv)
    psi = mp.matrix(16, 1)
    psi[0] = 1 / mp.sqrt(2)
    psi[15] = tau / mp.sqrt(2)
    val = (psi.H * Bop * psi)[0]
    # also the top eigenvalue of the Bell operator
    ev = mp.eighe(Bop)[0] if hasattr(mp, "eighe") else None
    return val, ev

def main():
    T = sp.symbols("T")
    for N, (paper, g, center, osize) in ROWS.items():
        sys.stdout.flush(); print(f"===== row {N} (paper {paper}, orbit {osize}) =====")
        orb = orbit(N)
        print(" orbit size", len(orb), "min", min(orb), "perm-inv element:", any(perm_invariant(x) for x in orb))
        f = f_of(N)
        beta = beta_of(f)
        print(" 16*beta =", (16 * beta).astype(int).tolist())
        # classical bound
        cl = max(abs(sum(beta[idx(s)] * np.prod([a[i][s[i]] for i in range(n)]) for s in S))
                 for a in itertools.product(itertools.product([1, -1], repeat=2), repeat=n))
        print(" classical bound", cl)
        from scipy.optimize import minimize
        rng = np.random.default_rng(N)
        bestv, bestth = -1, None
        for _ in range(200):
            x0 = rng.uniform(0, 2 * np.pi, 4)
            res = minimize(lambda th: -abs(P(beta, np.exp(1j * th))) ** 2, x0, method="BFGS", options={"gtol": 1e-12})
            if -res.fun > bestv:
                bestv, bestth = -res.fun, res.x
        best, it = bnb(beta, bestv)
        print(f" B&B: global max|P|^2 <= {best+1e-8:.12f}; attained {best:.12f}; max|P| = {np.sqrt(best):.12f} ({it} box evals)", flush=True)
        # closed form
        gp = sp.Poly(list(reversed(g)), T)
        print(" g irreducible over Q:", gp.is_irreducible, "; g(X^2) irreducible:",
              sp.Poly(gp.as_expr().subs(T, sp.Symbol('X') ** 2), sp.Symbol('X')).is_irreducible)
        mp.mp.dps = 60
        roots = [r for r in sp.Poly(gp.as_expr().subs(T, sp.Symbol('X') ** 2)).nroots(n=50) if r.is_real and r > 0]
        print(" positive real roots of g(X^2):", [sp.N(r, 15) for r in roots])
        inint = [r for r in roots if abs(r - center) < 5e-13]
        print(" roots within 5e-13 of center:", len(inint))
        Mclosed = mp.mpf(str(sp.N(inint[0], 55)))
        print(f" closed form M = {mp.nstr(Mclosed, 30)} ; |M - sqrt(bnb)| = {float(abs(Mclosed - mp.sqrt(best))):.2e}; rounds to {round(float(Mclosed),3)}")
        # refine the numerical max to 50 digits by local Newton-type optimization from B&B
        mp.mp.dps = 50
        bm = [mp.mpf(str(x)) for x in beta]
        def negabs2(*th):
            z = [mp.expj(t) for t in th]
            v = sum(bm[idx(s)] * mp.fprod([z[i] ** s[i] for i in range(n)]) for s in S)
            return abs(v) ** 2
        # coarse argmax via random restarts at float
        th = mp.findroot(lambda *t: [mp.diff(lambda *u: negabs2(*u), t, tuple(int(i == k) for i in range(4))) for k in range(4)],
                         [mp.mpf(x) for x in bestth])
        th = [th[i] for i in range(4)]
        M50 = mp.sqrt(negabs2(*th))
        print(f" 50-digit local max M = {mp.nstr(M50, 45)}")
        print(f" |M50 - closed| = {mp.nstr(abs(M50 - Mclosed), 5)}")
        z = [mp.expj(t) for t in th]
        val, _ = ghz_value(beta, z)
        print(f" GHZ strategy <B> = {mp.nstr(val.real, 45)} (imag {mp.nstr(val.imag, 3)})")
        print(f" g(M^2) at 50 digits = {mp.nstr(sum(c * (M50 ** 2) ** i for i, c in enumerate(g)), 5)}")

if __name__ == "__main__":
    main()
