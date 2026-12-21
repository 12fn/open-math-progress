"""Independent numerical test of D_f(eps) scaling. For a near-optimal strategy (state psi, reflections A_i^x on C^k),
minimise over local isometries V_i: C^k -> C^2 (x) C^K and a unit junk xi in (C^K)^n of
  E = max( ||V psi - g(a) (x) xi||, max_{i,x} ||V A_i^x psi - Q_i^x g(a) (x) xi|| ).
Upper estimate = best found; rigorous lower bound = max_i |Re<A0 psi,A1 psi> - Re a_i| / 2."""
import os, sys, json, itertools
os.environ["XLA_FLAGS"] = "--xla_force_host_platform_device_count=1"
import numpy as np, jax, jax.numpy as jnp
from scipy.optimize import minimize
jax.config.update("jax_enable_x64", True)

def X(u): return np.array([[0, np.conj(u)], [u, 0]], complex)

def P_of(fcoef, n):
    def P(z):
        return sum(c * np.prod([z[i] if s[i] else 1 for i in range(n)]) for s, c in fcoef.items())
    return P

def kron_list(ms):
    out = np.array([[1.0 + 0j]])
    for m in ms: out = np.kron(out, m)
    return out

def op_on(n, k, i, A):
    return kron_list([A if j == i else np.eye(k) for j in range(n)])

def bell(fcoef, n, As, k):
    B = 0
    for s, c in fcoef.items():
        B = B + c * kron_list([As[i][s[i]] for i in range(n)])
    return B

class Game:
    def __init__(self, fcoef, n, a):
        self.f, self.n, self.a = fcoef, n, np.array(a)
        self.P = P_of(fcoef, n)
        self.M = abs(self.P(self.a))
        wa = self.P(self.a) / self.M
        g = np.zeros(2 ** n, complex); g[0] = 1; g[-1] = wa; self.g = g / np.sqrt(2)
        self.Q = [[X(1), X(ai)] for ai in self.a]
        self.targets = [self.g] + [op_on(n, 2, i, self.Q[i][x]) @ self.g for i in range(n) for x in (0, 1)]

def strategy_vectors(game, As, psi, k):
    n = game.n
    return [psi] + [op_on(n, k, i, As[i][x]) @ psi for i in range(n) for x in (0, 1)]

def lower_bound(game, As, psi, k):
    n = game.n; lb = 0
    for i in range(n):
        v0 = op_on(n, k, i, As[i][0]) @ psi; v1 = op_on(n, k, i, As[i][1]) @ psi
        lb = max(lb, abs(np.real(np.vdot(v0, v1)) - np.real(game.a[i])) / 2)
    return lb

def extract(game, As, psi, k, K, restarts=6, seed=0, pnorm=40):
    n = game.n
    vecs = jnp.array(np.stack(strategy_vectors(game, As, psi, k)).reshape((-1,) + (k,) * n))
    tg = jnp.array(np.stack(game.targets).reshape((-1,) + (2,) * n))
    nv = vecs.shape[0]
    def unpack(x):
        o = 0; Vs = []
        for i in range(n):
            m = x[o:o + 2 * K * k * 2].reshape(2, 2 * K, k); o += 2 * K * k * 2
            Mc = m[0] + 1j * m[1]
            # polar isometry
            u, s, vh = jnp.linalg.svd(Mc, full_matrices=False)
            Vs.append((u @ vh).reshape(2, K, k))
        xi = x[o:o + 2 * K ** n].reshape(2, K ** n); xi = xi[0] + 1j * xi[1]
        xi = xi / jnp.linalg.norm(xi)
        return Vs, xi.reshape((K,) * n)
    letters = "abcdefgh"
    def errs(x):
        Vs, xi = unpack(x)
        out = vecs
        for i in range(n):
            # apply V_i on axis 1+i (input k) -> output (2,K) placed at end
            out = jnp.tensordot(out, Vs[i], axes=([1], [2]))  # removes axis 1, appends (2,K)
        # axes now: (nv, 2_1,K_1, 2_2,K_2, ...)
        perm = [0] + [1 + 2 * i for i in range(n)] + [2 + 2 * i for i in range(n)]
        out = jnp.transpose(out, perm).reshape(nv, 2 ** n, K ** n)
        ideal = tg.reshape(nv, 2 ** n)[:, :, None] * xi.reshape(1, 1, K ** n)
        return jnp.sqrt(jnp.sum(jnp.abs(out - ideal) ** 2, axis=(1, 2)) + 1e-300)
    def obj(x):
        e = errs(x); m = jnp.max(e)
        return m * jnp.sum((e / m) ** pnorm) ** (1.0 / pnorm)
    def objp(x, p):
        e = errs(x); m = jnp.max(e)
        return m * jnp.sum((e / m) ** p) ** (1.0 / p)
    vg = jax.jit(jax.value_and_grad(objp), static_argnums=1); ef = jax.jit(errs)
    rng = np.random.default_rng(seed)
    nparam = n * 2 * 2 * K * k + 2 * K ** n
    best = np.inf
    for r in range(restarts):
        x0 = rng.normal(size=nparam) * (0.3 if r else 0.02)
        if r <= 1:
            for i in range(n):
                m = np.zeros((2, 2, K, k)); m[0, 0, 0, 0] = 1; m[0, 1, 0, 1] = 1
                if k > 2: m[0, 0, 1, 2] = 1
                if k > 3: m[0, 1, 1, 3] = 1
                x0[i * 4 * K * k:(i + 1) * 4 * K * k] += np.stack([m[0].reshape(2 * K, k), m[1].reshape(2 * K, k)]).reshape(-1)
            x0[n * 4 * K * k] += 1
        x = x0
        for p in (16, 64, 256, 1024, 4096):
            res = minimize(lambda y: float(vg(y, p)[0]), x, jac=lambda y: np.asarray(vg(y, p)[1]), method="L-BFGS-B",
                           options=dict(maxiter=3000, ftol=1e-16, gtol=1e-13))
            x = res.x
            best = min(best, float(np.max(np.asarray(ef(x)))))
    return best
