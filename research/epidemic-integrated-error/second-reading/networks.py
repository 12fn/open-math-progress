"""Five test networks, their constants, and a driver for the integrator in nimfa.c.

Notation of ../every-network.md and ../small-seeds.md: A = B - S, eps = R_0 - 1, v_inf = a*omega with
|omega| = 1, X = v/a, w = x_1^T A x_1, lambda = largest eigenvalue of A. A seed is given by
ell = log(1/c_0) and a shape. Floating point, not a proof."""
import atexit
import ctypes
import os
import shutil
import subprocess
import tempfile
from math import exp, expm1, log

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DOUBLE = ctypes.c_double
POINTER = ctypes.POINTER(DOUBLE)
_library = None


def library():
    """Compile nimfa.c once, in a temporary folder that is removed at the end."""
    global _library
    if _library is None:
        folder = tempfile.mkdtemp()
        atexit.register(shutil.rmtree, folder, True)
        target = os.path.join(folder, "nimfa.so")
        subprocess.run([os.environ.get("CC", "gcc"), "-O2", "-shared", "-fPIC", "-o", target,
                        os.path.join(HERE, "nimfa.c"), "-lm"], check=True)
        _library = ctypes.CDLL(target)
    return _library


def pointer(v):
    return v.ctypes.data_as(POINTER)


def path(n):
    return np.diag(np.ones(n - 1), 1) + np.diag(np.ones(n - 1), -1)


def cycle(n):
    m = path(n)
    m[0, -1] = m[-1, 0] = 1
    return m


def random_network(rng, n):
    m = np.triu(rng.uniform(.2, 2, (n, n)) * (rng.random((n, n)) < .6), 1)
    m += np.diag(rng.uniform(.3, 1, n - 1), 1)
    return m + m.T


_rng = np.random.default_rng(5)
STAR = np.array([[0, 1, 1, 1], [1, 0, 0, 0], [1, 0, 0, 0], [1, 0, 0, 0.]])
# name: (weights up to scale, curing rates)
NETWORKS = {
    "path, curing rates 1, 1.7, 0.6": (path(3), [1, 1.7, .6]),
    "pair, curing rates 1, 2": (path(2), [1, 2.]),
    "4-cycle, one self-loop, rates 1, 1, 2, 0.5": (cycle(4) + np.diag([.5, 0, 0, 0]), [1, 1, 2, .5]),
    "random, 5 nodes": (random_network(_rng, 5), list(_rng.uniform(.5, 2, 5))),
    "star, 3 leaves, equal curing rates": (STAR, [1] * 4),
}


class Network:
    def __init__(self, weights, rates, eps):
        rates = np.array(rates, float)
        root = np.sqrt(rates)
        B0 = weights / np.linalg.eigvalsh(weights / np.outer(root, root))[-1]   # R_0 = 1
        self.n, self.eps, self.B = len(rates), eps, B0 * (1 + eps)
        S = np.diag(rates)
        self.A = self.B - S
        x1 = np.abs(np.linalg.eigh(B0 / np.outer(root, root))[1][:, -1] / root)
        x1 /= np.linalg.norm(x1)
        self.w = eps * (rates * x1 * x1).sum()

        # Steady state v = eps*z by Newton's method.
        z = x1 * (rates * x1**2).sum() / (rates * x1**3).sum()
        for _ in range(60):
            residual = (self.A @ z) / eps - z * (self.B @ z)
            jacobian = self.A / eps - np.diag(self.B @ z) - z[:, None] * self.B
            z = z - np.linalg.solve(jacobian, residual)
        self.a = eps * np.linalg.norm(z)
        self.omega = z / np.linalg.norm(z)

        # lambda - w from its own equation, so that no digits cancel.
        self.values, self.vectors = np.linalg.eigh(self.A)
        Q = np.linalg.svd(x1[None])[2][1:].T
        f = Q.T @ (rates * x1)
        lam = self.values[-1]
        for _ in range(5):
            self.gap = eps**2 * f @ np.linalg.solve(lam * np.eye(self.n - 1) - Q.T @ self.A @ Q, f)
            lam = self.w + self.gap
        self.lam = lam

        # The constants s and K_f of the limiting network.
        G = np.linalg.pinv(S - B0, rcond=1e-9)
        f = rates * x1 - x1 * (rates * x1 * x1).sum()
        self.s = (rates * x1**2).sum()
        self.Kf = f @ G @ f / self.s**2

    def run(self, ell, shape=None, cut=1e9, skip=60, fast_step=.01, step=.4):
        """Integrate from the seed with log(1/c_0) = ell. shape None means parallel to the steady state.
        While the seed is far below e^-40 the equation is linear to all digits, and that part is exact."""
        d = self.omega if shape is None else np.array(shape, float)
        d = d / (self.omega @ d)
        if not ((exp(-ell) * d <= self.omega * (1 + 1e-12)).all() and (d >= 0).all()):
            return None                                   # the seed would exceed the steady state
        L, t0 = ell + log(-expm1(-ell)), 0.
        if ell > skip:
            t0 = (ell - 40) / self.lam
            values = self.values.copy()
            values[-1] = self.lam
            x = self.vectors @ (np.exp(values * t0 - ell) * (self.vectors.T @ d))
        else:
            x = exp(-ell) * d
        x, out = np.ascontiguousarray(x), np.zeros(6)
        step /= max(1, abs(self.values).max() / 2.5)
        library().run(self.n, pointer(np.ascontiguousarray(self.A)), pointer(np.ascontiguousarray(self.B)),
                      DOUBLE(self.a), pointer(self.omega.copy()), DOUBLE(self.w), DOUBLE(self.lam), DOUBLE(L),
                      pointer(x), DOUBLE(t0), DOUBLE((max(L, 0) + 40) / self.w), DOUBLE(fast_step),
                      DOUBLE(50.), DOUBLE(step), DOUBLE(cut), pointer(out))
        main = self.gap / (self.w * self.lam) * ell       # (1/w - 1/lambda) log(1/c_0)
        return dict(I=out[0], I2=out[1], R=out[2], quadrature=out[3] - main, main=main, outside=out[4])


def one_node(n, i):
    return [1. if j == i else 0. for j in range(n)]
