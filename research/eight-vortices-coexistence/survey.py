"""Numerical evidence only. No assertion here is used in the proof."""

from explore import pts, solve
import json
import numpy as np
from scipy.optimize import minimize, brentq
from scipy.spatial.distance import pdist

rng = np.random.default_rng(20261222)
A, B = json.load(open("cert.json"))


def patch(data, t):
    i = int(t * 50)
    return np.array(data[i], float) @ ((50 * t - i - 0.5) ** np.arange(9)) / 1e22


def from_cert(data, t):
    p = pts(patch(data, t)[:8], 0 if data is B else np.sqrt(t / 100))
    q = 1 / (1 + np.sum(p * p, axis=1))
    return np.column_stack([2 * q[:, None] * p, 2 * q - 1])


def loss(x):
    v = x.reshape(8, 3)
    r = v[:, None] - v
    d2 = (r * r).sum(axis=2) + 2 * np.eye(8)
    return -np.log(d2 / 2).sum() / 4, -(r / d2[:, :, None]).sum(axis=1).ravel()


def cons(x):
    v = x.reshape(8, 3)
    return np.r_[(v * v).sum(axis=1) - 1, v[:, 2].sum() - mu]


def jac(x):
    return np.vstack(
        [np.eye(8).repeat(3, axis=1) * (2 * x), np.tile([0.0, 0.0, 1.0], 8)]
    )


def sig(v):
    return np.r_[np.sort(v[:, 2]), np.sort(pdist(v))]


for mu in (3.052, 3.06, 3.073, 3.074, 3.09, 3.12, 3.125):
    t = brentq(lambda r: patch(A, r)[8] - mu, 1.374, 2.899)
    refs = [from_cert(B, 10 * (mu - 3.04)), from_cert(A, t)]
    H = [loss(v.ravel())[0] for v in refs]
    counts = [0] * 4
    for trial in range(64):
        v = rng.normal(size=(8, 3))
        v[:, 2] += 0.75
        x = (v / np.linalg.norm(v, axis=1)[:, None]).ravel()
        z = minimize(
            loss,
            x,
            jac=True,
            constraints=dict(type="eq", fun=cons, jac=jac),
            method="SLSQP",
            options=dict(ftol=1e-12, maxiter=500),
        )
        if not z.success or np.linalg.norm(cons(z.x)) > 1e-8:
            counts[3] += 1
            continue
        for i, p in enumerate(refs):
            if (
                abs(z.fun - H[i]) < 1e-8
                and max(abs(sig(z.x.reshape(8, 3)) - sig(p))) < 1e-4
            ):
                counts[i] += 1
                break
        else:
            counts[2] += 1
            print("Other", z.fun - min(H), np.round(np.sort(z.x[2::3]), 6))
    print(mu, counts, flush=True)
