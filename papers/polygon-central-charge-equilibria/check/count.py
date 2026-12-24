"""Counts all equilibria and their types by a search that does not use the symmetry, in the plane and in space.
Newton's method from many random starting points, with the polygon turned by an arbitrary angle. Ordinary floating point: evidence, not a proof.
The values of q lie in every regime of Theorem 1, some of them one percent away from a threshold."""
import numpy as np

rng = np.random.default_rng(11)


def derivatives(X, P, w, b):
    "Gradient, matrix of second derivatives, and the size of the largest single pushes"
    dim = P.shape[1]
    G, H, size = np.zeros_like(X), np.zeros((len(X), dim, dim)), np.zeros(len(X))
    for a, weight in zip(P, w):
        v = X - a
        d = (v * v).sum(1)
        g = -2 * b * weight * d ** (-b - 1)
        G += g[:, None] * v
        size += np.abs(g) * np.sqrt(d)
        H += (4 * b * (b + 1) * weight * d ** (-b - 2))[:, None, None] * v[:, :, None] * v[:, None, :]
        H += g[:, None, None] * np.eye(dim)
    return G, H, size


def search(n, b, q, dim, starts):
    turn = rng.uniform(0, 2 * np.pi) + 2 * np.pi * np.arange(n) / n
    P = np.zeros((n + 1, dim))
    P[:n, 0], P[:n, 1] = np.cos(turn), np.sin(turn)
    w = np.append(np.ones(n), q)
    if q == 0:
        P, w = P[:n], w[:n]
    X = rng.normal(size=(starts, dim))
    if dim == 3:
        X[: starts // 2, 2] *= 0.05
    X /= np.linalg.norm(X, axis=1)[:, None]
    X *= np.where(rng.random(starts) < 0.5, rng.uniform(0.02, 1.8, starts), np.exp(rng.uniform(-3.5, 3.5, starts)))[:, None]
    with np.errstate(all="ignore"):
        for _ in range(60):
            G, H, size = derivatives(X, P, w, b)
            scale = np.abs(H).max((1, 2))
            use = np.isfinite(scale) & (scale > 0) & np.isfinite(G).all(1)
            X, G, H, scale = X[use], G[use], H[use], scale[use]
            H = H / scale[:, None, None]
            H[np.abs(np.linalg.det(H)) < 1e-13] += 1e-3 * np.eye(dim)
            step = np.linalg.solve(H, (G / scale[:, None])[:, :, None])[:, :, 0]
            length = np.linalg.norm(step, axis=1)
            room = 0.3 * np.sqrt(((X[:, None, :] - P[None]) ** 2).sum(2)).min(1)
            X = X - np.minimum(1, room / (length + 1e-300))[:, None] * step
        G, H, size = derivatives(X, P, w, b)
        good = (np.linalg.norm(G, axis=1) < 1e-10 * size) & (np.linalg.norm(X, axis=1) < 1e4)
    found = []
    for x, h in zip(X[good], H[good]):
        if all(np.linalg.norm(x - y) > 1e-5 for y in (f[0] for f in found)):
            place = "off" if dim == 3 and abs(x[2]) > 1e-6 else "in"
            found.append((x, (place, int((np.linalg.eigvalsh(h) < 0).sum()))))
    kinds = [k for _, k in found]
    return {k: kinds.count(k) for k in set(kinds)}


def thresholds(n, b):
    r = np.linspace(1e-3, 1, 20001)[:, None]
    z = np.cos(np.pi / n - 2 * np.pi * np.arange(n) / n)
    d = 1 + r * r - 2 * r * z
    return (r[:, 0] ** (2 * b + 1) * ((z - r) * d ** (-b - 1)).sum(1)).max(), ((1 - r * z) * d ** (-b - 1)).sum(1).max()


def expected(n, qp, qm, q, dim):
    "Theorems 1 and 2: (place, number of negative directions) -> how many"
    if q == 0:
        minima, saddles = 1, n
    elif 0 < q < qp or -qm < q < -n:
        minima, saddles = n, 2 * n
    else:
        minima, saddles = 0, n
    out = {("in", dim - 2): minima, ("in", dim - 1): saddles}
    if dim == 3 and -n < q < 0:
        out[("off", 1)] = 2
    return {k: v for k, v in out.items() if v}


cases = 0
for n in (3, 4, 5, 6, 8):
    for b in (0.3, 0.5, 1.0, 2.0):
        qp, qm = thresholds(n, b)
        for q in (2 * qp, 1.01 * qp, 0.99 * qp, 0.3 * qp, 0, -0.3 * n, -0.98 * n, -n,
                  -n - 0.3 * (qm - n), -n - 0.99 * (qm - n), -n - 1.01 * (qm - n), -2 * qm):
            for dim in (2, 3):
                want = expected(n, qp, qm, q, dim)
                for attempt in range(4):         # more starting points if some equilibrium was missed
                    got = search(n, b, q, dim, (500 if dim == 2 else 800) * 4**attempt)
                    assert all(got[k] <= want.get(k, 0) for k in got), ("too many", n, b, q, dim, got, want)
                    if got == want:
                        break
                assert got == want, (n, b, q, dim, got, want)
                cases += 1
print("count.py: number, place and type as in Theorems 1 and 2 in all", cases, "cases")
