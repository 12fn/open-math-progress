"""Numerical evidence only (see CONJECTURES.md). Fixed-speed searches, then steps at fixed momentum. Not used in the proof."""

import numpy as np
from scipy.optimize import minimize, root
from scipy.optimize._numdiff import approx_derivative
from scipy.spatial.distance import cdist

rng = np.random.default_rng(10)


def evaluate(t, points=False):
    a = t[:8]
    b = np.r_[0.0, t[8:]]
    s, c, u, v = np.sin(a), np.cos(a), np.cos(b), np.sin(b)
    P = np.stack([s * u, s * v, c], axis=1)
    if points:
        return P
    D = 1 - P @ P.T
    np.fill_diagonal(D, 1)
    G = (0.5 / D) @ P
    G[:, 2] -= w
    f = -np.log(D).sum() / 4 - w * c.sum()
    return f, np.r_[
        c * (G[:, 0] * u + G[:, 1] * v) - G[:, 2] * s,
        s[1:] * (G[1:, 1] * u[1:] - G[1:, 0] * v[1:]),
    ]


for w in [1.90, 1.94, 1.95, 1.96, 2.0, 2.1]:

    def grad(t):
        return evaluate(t)[1]

    seeds = [rng.uniform(0.1, 3, 15) for _ in range(12)]
    r = min(
        [minimize(evaluate, t, jac=True, method="BFGS", tol=1e-10) for t in seeds],
        key=lambda z: z.fun,
    )
    t = root(grad, r.x, tol=1e-11).x
    p = evaluate(t, True)
    h = approx_derivative(grad, t)
    rot = p.copy()
    rot[:, :2] *= -1
    print(
        w,
        "mu",
        p[:, 2].sum(),
        "eigmin",
        np.linalg.eigvalsh(h)[0],
        "residual",
        np.linalg.norm(grad(t)),
        "C2 mismatch",
        cdist(rot, p).min(axis=1).max(),
        "heights",
        np.sort(p[:, 2]),
    )
    if w == 1.96:
        print(t.tolist())
# Follow the asymmetric minimum from w=2.1 down to loss of definiteness at fixed momentum.
from scipy.linalg import null_space


def equations(v):
    global w
    w = v[-1]
    return np.r_[grad(v[:-1]), evaluate(v[:-1], True)[:, 2].sum() - target]


def restricted(t):
    P = evaluate(t, True)
    h = approx_derivative(grad, t)
    A = approx_derivative(lambda x: evaluate(x, True).sum(axis=0), t)
    Q = null_space(A)
    return np.linalg.eigvalsh(Q.T @ h @ Q)[0]


for target in [3.2, 3.12, 3.08, 3.06, 3.04, 3.02, 3.00, 2.98, 2.96, 2.94, 2.92, 2.90]:
    z = root(equations, np.r_[t, w], tol=1e-11)
    if np.linalg.norm(equations(z.x)) > 1e-8:
        print("stop", target)
        break
    t = z.x[:-1]
    p = evaluate(t, True)
    print(
        "continued",
        target,
        "w",
        w,
        "fixed min",
        restricted(t),
        "heights",
        np.round(np.sort(p[:, 2]), 6),
    )


def unfold(q):
    return np.r_[q[:4], q[:4], q[4:], np.pi, np.pi + q[4:]]


def red(q):
    return evaluate(unfold(q))[0]


w = 1.83
q = min(
    [minimize(red, rng.uniform(0.2, 3, 7), method="BFGS") for _ in range(15)],
    key=lambda x: x.fun,
).x
for target in [3.0, 3.06, 3.1, 3.12, 3.14, 3.16]:
    z = root(equations, np.r_[unfold(q), w], tol=1e-11)
    t = z.x[:-1]
    print(
        "C2",
        target,
        w,
        restricted(t),
        np.linalg.norm(equations(z.x)),
        np.round(np.sort(evaluate(t, True)[:, 2]), 4),
    )
