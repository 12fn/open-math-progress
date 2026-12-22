"""How often does a random signal have a second minimizer?  Needs numpy.

  python3 random_signals.py N L TRIALS SEED [real] [window]

W = 2L.  The window is all ones, or with "window" a fresh complex Gaussian one per trial.
Signals are standard complex Gaussian (or real), rounded to multiples of 2^-40.

Method, different from the referee's barrier method.  Write U for the measured lag sums
(matrices Y = sum of coefficients times lag patterns) and Q for an orthonormal basis of the
complement of x.  Exactly one of these holds:
  (a) some H with all lag sums zero has Q*HQ positive definite, or
  (b) some nonzero Y in U has Yx = 0 and Y positive semidefinite.
We minimize tr F(Q*YQ) over all Y in U with Yx = 0, with a trust-region Newton method and no
constraints.  Here F is convex with F'(t) = (t + sqrt(t^2 + 1))/2 > 0.  In case (a) the minimum
is attained, and there the positive definite matrix F'(Q*YQ) is of the form Q*HQ.  Otherwise
the value falls without bound.  If Q*YQ becomes negative definite on the way, then -Y proves
that the true matrix is the only minimizer.

"second minimizer": for the all-ones window every case counted here is checked again in exact
integer arithmetic: H has whole-number entries, its lag sums vanish, and xx* + H is positive
definite.  "unique": floating point, smallest eigenvalue of -Q*YQ above 1e-7 with |Y| = 1.
For random windows the trace is not fixed, and we ask for a second matrix with smaller trace.
Those cases are checked in floating point only.
"""
import sys
import numpy as np

BITS = 40


def sections(N, L, W):
    R = -(-(N + W - 1) // L)
    return [[i for i in range(N) if 0 <= r*L - i < W] for r in range(R)]


def patterns(N, L, W, w):
    """Hermitian matrices whose pairings with B are the real and imaginary lag sums of B."""
    out = []
    for r, J in enumerate(sections(N, L, W)):
        for d in range(W):
            pairs = [(i, i + d) for i in J if i + d in J]
            if not pairs:
                continue
            A = np.zeros((N, N), complex)
            for i, j in pairs:
                A[i, j] = np.conj(w[r*L - i])*w[r*L - j]
            if d == 0:
                out.append(A)
            else:
                out += [A + A.conj().T, 1j*A - 1j*A.conj().T]
    A = np.array(out)
    flat = np.concatenate([A.real.reshape(len(A), -1), A.imag.reshape(len(A), -1)], 1)
    u, s, v = np.linalg.svd(flat, full_matrices=False)
    v = v[s > 1e-9*s[0]]
    return (v[:, :N*N] + 1j*v[:, N*N:]).reshape(-1, N, N)


def null(A):
    u, s, v = np.linalg.svd(A)
    return v[(s > 1e-10*s[0]).sum():]


def step(g, H, radius):
    """Minimize g.p + p.H.p/2 over |p| <= radius."""
    lam, V = np.linalg.eigh(H)
    lam = np.maximum(lam, 0)
    c = V.T @ g
    size = lambda mu: np.linalg.norm(c/(lam + mu))
    lo = 1e-15*max(lam[-1], 1e-300) + 1e-300
    if size(lo) <= radius:
        return -V @ (c/(lam + lo))
    hi = np.linalg.norm(g)/radius + lo
    for _ in range(60):
        mid = np.sqrt(lo*hi)
        lo, hi = (mid, hi) if size(mid) > radius else (lo, mid)
        if hi < 1.01*lo:
            break
    return -V @ (c/(lam + hi))


def decide(x, B, trace_block):
    """Returns ('unique', margin), ('second', S, Q) or ('undecided', None)."""
    N = len(x)
    x = x/np.linalg.norm(x)
    basis = B
    if trace_block:                       # one more unknown c >= 0 in front of the identity
        basis = np.concatenate([B, np.eye(N, dtype=complex)[None]])
    Yx = np.einsum('kij,j->ik', basis, x)
    T = null(np.concatenate([Yx.real, Yx.imag]))
    Q = np.linalg.svd(x[:, None])[0][:, 1:]
    Z = Q.conj().T @ np.tensordot(T, basis, 1) @ Q
    n = N - 1
    if trace_block:
        big = np.zeros((len(T), N, N), complex)
        big[:, :n, :n] = Z
        big[:, n, n] = T[:, -1]
        Z, n = big, N
    flat = np.concatenate([Z.real.reshape(len(Z), -1), Z.imag.reshape(len(Z), -1)], 1)
    flat = np.linalg.svd(flat, full_matrices=False)[2]
    Z = (flat[:, :n*n] + 1j*flat[:, n*n:]).reshape(-1, n, n)
    Z = (Z + Z.conj().transpose(0, 2, 1))/2
    k = len(Z)

    def value(z):
        e, U = np.linalg.eigh(np.tensordot(z, Z, 1))
        root = np.sqrt(e*e + 1)
        return ((e*e + e*root + np.arcsinh(e))/4).sum(), e, U

    def slope(e):
        root = np.sqrt(e*e + 1)
        return np.where(e > 0, (e + root)/2, 0.5/(root + abs(e)))

    z, radius = np.zeros(k), 1.0
    f, e, U = value(z)
    for _ in range(400):
        size = np.linalg.norm(z)
        if e[-1] < -1e-7*size:
            return 'unique', -e[-1]/size
        p = slope(e)
        root = np.sqrt(e*e + 1)
        E = e[:, None] - e[None, :]
        with np.errstate(divide='ignore', invalid='ignore'):
            phi = np.where(abs(E) > 1e-5*(1 + abs(e[:, None])), (p[:, None] - p[None, :])/E,
                           (p/root)[:, None])
        V = U.conj().T @ Z @ U
        g = np.einsum('kaa,a->k', V, p).real
        G = V.reshape(k, -1)
        H = ((G.conj()*phi.ravel()) @ G.T).real
        if np.linalg.norm(g) < 1e-6*p[0]:
            break
        moved = False
        while radius > 1e-12*max(1, size):
            q = step(g, H, radius)
            model = -(g @ q + q @ H @ q/2)
            f1, e1, U1 = value(z + q)
            if f - f1 > 0.1*model > 0:
                moved = True
                if f - f1 > 0.7*model:
                    radius = max(radius, 3*np.linalg.norm(q))
                z, f, e, U = z + q, f1, e1, U1
                break
            radius = np.linalg.norm(q)/4
        if not moved:
            break
    return 'second', (U*slope(e)) @ U.conj().T, Q


def lift_back(x, S, Q, B, trace_block):
    """H with zero lag sums and Q*HQ close to S, by least squares in the remaining entries."""
    N = len(x)
    n = N - 1
    x = x/np.linalg.norm(x)
    H0 = Q @ S[:n, :n] @ Q.conj().T
    rows, target = B, np.zeros(len(B))
    if trace_block:
        rows = np.concatenate([B, np.eye(N, dtype=complex)[None]])
        target = np.append(target, -S[n, n].real)
    Yx = np.einsum('kij,j->ki', rows, x)            # <Y, x a* + a x*> = 2 Re(a* Y x)
    M = 2*np.concatenate([Yx.real, Yx.imag], 1)
    rhs = target - np.einsum('kij,ji->k', rows, H0).real
    a, *_ = np.linalg.lstsq(M, rhs, rcond=1e-11)
    a = a[:N] + 1j*a[N:]
    H = H0 + np.outer(x, a.conj()) + np.outer(a, x.conj())
    return (H + H.conj().T)/2, np.linalg.norm(M @ a_real(a) - rhs)


def a_real(a):
    return np.concatenate([a.real, a.imag])


def scale_down(x, H, Q):
    """A factor t for which xx* + tH has the best chance to be positive definite."""
    best = (-1.0, 0.0)
    size = np.linalg.norm(H, 2)
    X = np.outer(x, x.conj())
    for s in range(-6, 60):
        t = np.linalg.norm(x)**2/size*2.0**-s
        lam = np.linalg.eigvalsh(X + t*H)[0]
        best = max(best, (lam, t))
    return best


def positive_definite(re, im):
    """Exact test for the Hermitian integer matrix re + i im (fraction-free elimination)."""
    n = len(re)
    A = [list(re[i]) + [-v for v in im[i]] for i in range(n)]
    A += [list(im[i]) + list(re[i]) for i in range(n)]
    prev = 1
    for k in range(2*n):
        p = A[k][k]
        if p <= 0:
            return False
        for i in range(k + 1, 2*n):
            c = A[i][k]
            A[i] = A[i][:k+1] + [(A[i][j]*p - c*A[k][j])//prev for j in range(k + 1, 2*n)]
        prev = p
    return True


def exact(N, L, W, xr, xi, H, bits=2*BITS):
    """Round H to integers, repair the lag sums, and test xx* + H exactly.  All-ones window.
    x = (xr + i xi)/2^BITS and H is on the scale of xx*.  Returns the integer matrix or None."""
    q = 2.0**bits
    K = {}
    for i in range(N):
        for j in range(i, N):
            K[i, j] = [int(H[i, j].real*q), int(H[i, j].imag*q) if i < j else 0]
    J = sections(N, L, W)
    for d in range(1, W):                 # each section's first pair is new when r falls
        for r in reversed(range(len(J))):
            pairs = [(i, i + d) for i in J[r] if i + d in J[r]]
            if pairs:
                for c in (0, 1):
                    K[pairs[0]][c] -= sum(K[p][c] for p in pairs)
    groups = {}
    for i in range(N):                    # the diagonal: sums over i with equal ceil(i/L)
        groups.setdefault(-(-i // L), []).append(i)
    for G in groups.values():
        K[G[0], G[0]][0] -= sum(K[i, i][0] for i in G)
    for r, s in enumerate(J):
        for d in range(W):
            for c in (0, 1):
                assert sum(K[i, i + d][c] for i in s if i + d in s) == 0
    assert any(any(v) for v in K.values())
    re = [[xr[i]*xr[j] + xi[i]*xi[j] + K[min(i, j), max(i, j)][0] for j in range(N)]
          for i in range(N)]
    im = [[xi[i]*xr[j] - xr[i]*xi[j] + (K[i, j][1] if i <= j else -K[j, i][1])
           for j in range(N)] for i in range(N)]
    return K if positive_definite(re, im) else None


def run(N, L, trials, seed, real=False, window=False, keep=None):
    W = 2*L
    rng = np.random.default_rng(seed)
    count = {'second': 0, 'unique': 0, 'undecided': 0}
    margins = []
    if not window:
        B = patterns(N, L, W, np.ones(W))
    for t in range(trials):
        if window:
            B = patterns(N, L, W, rng.normal(size=W) + 1j*rng.normal(size=W))
        xr = [int(v) for v in np.rint(rng.normal(size=N)*2**BITS)]
        xi = [0]*N if real else [int(v) for v in np.rint(rng.normal(size=N)*2**BITS)]
        x = (np.array(xr, float) + 1j*np.array(xi, float))/2**BITS
        ans = decide(x, B, window)
        kind = ans[0]
        if kind == 'second':
            kind = 'undecided'
            H, res = lift_back(x, ans[1], ans[2], B, window)
            lam, s = scale_down(x, H, ans[2])
            if window:
                ok = lam > 1e-9*np.linalg.norm(x)**2 and res < 1e-9 and np.trace(H).real < 0
            else:
                K = exact(N, L, W, xr, xi, s*H) if lam > 0 else None
                ok = K is not None
                if ok and keep is not None:
                    keep.append((lam/np.linalg.norm(x)**2, t, xr, xi, K))
            if ok:
                kind = 'second'
                margins.append(lam/np.linalg.norm(x)**2)
        count[kind] += 1
    return count, margins


if __name__ == '__main__':
    N, L, trials, seed = map(int, sys.argv[1:5])
    real, window = 'real' in sys.argv, 'window' in sys.argv
    c, m = run(N, L, trials, seed, real, window)
    print(f"N={N} L={L} W={2*L} {'real' if real else 'complex'} signals, "
          f"{'random' if window else 'all-ones'} window, seed {seed}: {trials} trials, "
          f"second minimizer {c['second']}, unique {c['unique']}, undecided {c['undecided']}"
          + (f", median margin {np.median(m):.1e}" if m else ''), flush=True)
