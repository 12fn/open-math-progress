# Independent audit numerics for the Y-stabilized complete k-uniform hypergraph state.
# Written from scratch from the definition H(x) = 2^{-N/2} (-1)^{C(|x|,k)}; uses none of the grind's code.
import sys, math, numpy as np
from math import comb
from scipy.optimize import minimize
import mpmath as mp

rng = np.random.default_rng(12345)

def signs(N, k):
    return np.array([(-1) ** (comb(t, k) % 2) for t in range(N + 1)], dtype=float)

def y_eigen(N, k):
    # Y^{(x)N}|x> = i^N (-1)^{|x|} |xbar>.  Eigen iff lam*s(N-w) = i^N (-1)^w s(w) for all w.
    s = [(-1) ** (comb(t, k) % 2) for t in range(N + 1)]
    vals = set()
    for w in range(N + 1):
        vals.add((1j ** N) * ((-1) ** w) * s[w] / s[N - w])
    return vals.pop() if len(vals) == 1 else None

def overlap_general(alpha, beta, s, N):
    # bra factors (alpha_i, beta_i) in computational basis; overlap = sum_x conj(prod) * H(x)
    poly = np.array([1.0 + 0j])
    for i in range(N):
        poly = np.convolve(poly, np.array([np.conj(alpha[i]), np.conj(beta[i])]))
    return 2.0 ** (-N / 2) * np.dot(s, poly)

def alt_opt(N, s, alpha, beta, iters=400, tol=1e-15):
    alpha = alpha.copy(); beta = beta.copy()
    prev = -1
    for it in range(iters):
        for i in range(N):
            poly = np.array([1.0 + 0j])
            for j in range(N):
                if j != i:
                    poly = np.convolve(poly, np.array([np.conj(alpha[j]), np.conj(beta[j])]))
            X = np.dot(s[:-1], poly); Y = np.dot(s[1:], poly)
            nrm = math.sqrt(abs(X) ** 2 + abs(Y) ** 2)
            alpha[i] = X / nrm; beta[i] = Y / nrm   # conj(alpha)*X + conj(beta)*Y = nrm
        val = abs(overlap_general(alpha, beta, s, N))
        if abs(val - prev) < tol:
            break
        prev = val
    return val, alpha, beta

def rand_state(N):
    v = rng.normal(size=(N, 2)) + 1j * rng.normal(size=(N, 2))
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    return v[:, 0], v[:, 1]

def sym_overlap(theta, phi, s, N):
    t = np.arange(N + 1)
    binom = np.array([comb(N, j) for j in range(N + 1)], dtype=float)
    c, sn = math.cos(theta / 2), math.sin(theta / 2)
    terms = binom * s * c ** (N - t) * sn ** t * np.exp(-1j * phi * t)
    return abs(terms.sum()) * 2.0 ** (-N / 2)

def sym_scan(N, s, n=1441):
    t = np.arange(N + 1)
    binom = np.array([comb(N, j) for j in range(N + 1)], dtype=float)
    phis = np.linspace(0, 2 * math.pi, n, endpoint=False)
    E = np.exp(-1j * np.outer(phis, t))
    best = (0, None)
    for th in np.linspace(0, math.pi, n):
        c, sn = math.cos(th / 2), math.sin(th / 2)
        w = binom * s * c ** (N - t) * sn ** t
        v = np.abs(E @ w) * 2.0 ** (-N / 2)
        i = int(np.argmax(v))
        if v[i] > best[0]:
            best = (v[i], (th, phis[i]))
    th, ph = best[1]
    res = minimize(lambda p: -sym_overlap(p[0], p[1], s, N), [th, ph], method='Nelder-Mead',
                   options={'xatol': 1e-13, 'fatol': 1e-16, 'maxiter': 20000})
    return -res.fun, res.x, best

def lbfgs_general(N, s, x0):
    # parametrize each site by (theta_i, phi_i)
    def f(p):
        th, ph = p[:N], p[N:]
        al = np.cos(th / 2) + 0j; be = np.sin(th / 2) * np.exp(1j * ph)
        return -abs(overlap_general(al, be, s, N))
    r = minimize(f, x0, method='L-BFGS-B', options={'maxiter': 5000, 'gtol': 1e-12, 'ftol': 1e-16})
    return -r.fun

def exact_symmetric_mp(N, k, dps=50):
    """Independent high-precision symmetric optimum: maximize |sum_t C(N,t)s(t) a^{N-t} b^t| over the
    Bloch sphere via 2D grid + mpmath Newton/findroot on the real-axis X-basis chart."""
    mp.mp.dps = dps
    s = [(-1) ** (comb(t, k) % 2) for t in range(N + 1)]
    def g(theta, phi):
        c, sn = mp.cos(theta / 2), mp.sin(theta / 2)
        tot = mp.mpc(0)
        for t in range(N + 1):
            tot += comb(N, t) * s[t] * c ** (N - t) * sn ** t * mp.expj(-phi * t)
        return abs(tot) / mp.mpf(2) ** (mp.mpf(N) / 2)
    return g

def main():
    out = []
    cases = [(4, 16), (4, 32), (4, 48), (5, 32)]
    if len(sys.argv) > 1:
        cases = [tuple(map(int, a.split(','))) for a in sys.argv[1:]]
    for r, N in cases:
        D = 2 ** r; k = D // 2 + 1; a = math.pi / D; c = math.cos(a)
        s = signs(N, k)
        lam_y = y_eigen(N, k)
        A = 4 * math.tan(a) / (D * math.sin(2 * a))
        lead = N * A * A * c ** (2 * N)
        J = range(1, D // 2, 2)
        B = 2 / D * sum(math.cos(j * a) ** (N - 2) for j in J)
        lam29 = 2 / D * sum(np.sign(math.cos(j * a)) * math.cos(math.pi / 4 - j * a) ** N / abs(math.cos(2 * j * a))
                            for j in range(1, D, 2))
        # symmetric scan
        sv, sx, coarse = sym_scan(N, s, n=721 if N > 32 else 1441)
        # general alternating from random starts
        best_alt = 0; vals = []
        nstarts = 120
        for _ in range(nstarts):
            al, be = rand_state(N)
            v, _, _ = alt_opt(N, s, al, be)
            vals.append(v); best_alt = max(best_alt, v)
        # alternating from computational-basis and X-basis endpoints and random perturbations of the sym optimum
        th, ph = sx
        al0 = np.full(N, math.cos(th / 2) + 0j); be0 = np.full(N, math.sin(th / 2) * np.exp(1j * ph))
        pert = 0
        for _ in range(20):
            al = al0 + 0.05 * (rng.normal(size=N) + 1j * rng.normal(size=N))
            be = be0 + 0.05 * (rng.normal(size=N) + 1j * rng.normal(size=N))
            nr = np.sqrt(abs(al) ** 2 + abs(be) ** 2); al /= nr; be /= nr
            v, _, _ = alt_opt(N, s, al, be); pert = max(pert, v)
        # L-BFGS from random angles
        lb = 0
        for _ in range(30):
            x0 = np.concatenate([rng.uniform(0, math.pi, N), rng.uniform(0, 2 * math.pi, N)])
            lb = max(lb, lbfgs_general(N, s, x0))
        # |+>^N and |->^N values
        plus = sym_overlap(math.pi / 2, 0, s, N); minus = sym_overlap(math.pi / 2, math.pi, s, N)
        line = (f"r={r} D={D} k={k} N={N} Yeig={lam_y} |+>={plus:.15f} |->={minus:.15f}\n"
                f"  symmetric scan+NM : {sv:.15f} at theta={sx[0]:.10f} phi={sx[1]:.10f} (coarse {coarse[0]:.12f})\n"
                f"  alternating {nstarts} random starts: best {best_alt:.15f}; worst {min(vals):.6f}; "
                f"#within 1e-10 of best {sum(v > best_alt - 1e-10 for v in vals)}\n"
                f"  alternating from perturbed sym opt: {pert:.15f}\n"
                f"  L-BFGS 30 random starts: {lb:.15f}\n"
                f"  M-1/2 (best) = {max(sv, best_alt, pert, lb) - 0.5:.6e}\n"
                f"  N B^2 = {N * B * B:.6e}   N A^2 c^2N = {lead:.6e}   lambda29 = {lam29:.6e}\n"
                f"  ratio (M-1/2)/(N A^2 c^2N) = {(max(sv, best_alt, pert, lb) - 0.5) / lead:.6f}; "
                f"(M-1/2)/(NB^2) = {(max(sv, best_alt, pert, lb) - 0.5) / (N * B * B):.6f}\n"
                f"  3/4-E_G = M^2-1/4 = {max(sv, best_alt, pert, lb) ** 2 - 0.25:.6e}\n")
        print(line, flush=True)
        out.append(line)

if __name__ == '__main__':
    main()
