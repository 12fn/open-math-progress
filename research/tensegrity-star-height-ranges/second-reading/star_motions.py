"""Test of additions.md, section 3: stars with a centre member under force, built from coordinates.

Every member is a bar. For each star the program finds the stress space and the first-order motions
modulo rigid motions, and the energy of the stress on them. Only the sign of P(K) is taken from
proof.md, section 3, and compared. Where the energy takes both signs, the program solves all length
equations at distance t along a null direction. Where it is positive, it searches for such a shape
from 20 starts and reports the least length error. Floating point, not a proof. Needs numpy."""
from math import atan2, copysign, cos, exp, gcd, log, pi, sin, sqrt

import numpy as np

rng = np.random.default_rng(1222)


def P(K, n, v, g):
    """The polynomial of proof.md, section 3. Its sign decides prestress stability."""
    a, b = sin(pi * v / n)**2, sin(pi * (n // 2) / n)**2
    d, e = 1 - a, copysign(1, g)
    U, T, W = d / g**2, K - e, K + e
    return (a * (U * T + 2 * K * d) * (U * W + 2 * K * (K * K - d))
            - b * (K * K - 1) * ((U - e * d * K)**2 - a * K * K * (K * K - d)))


def star(n, v, g, H):
    """Points (upper ring, lower ring, two centres) and members (struts, cables, spokes, centre member)."""
    s, c, G = sin(pi * v / n), cos(pi * v / n), g / H
    assert 1 + 2 * G > 0
    # The angle at which the forces balance. Lower point j sits at 2 pi j/n + twist.
    twist = atan2(-sqrt(1 + 2 * G + s * s * G * G), G * c) - pi * v / n
    upper = [(cos(2 * pi * i / n), sin(2 * pi * i / n), H) for i in range(n)]
    lower = [(cos(2 * pi * i / n + twist), sin(2 * pi * i / n + twist), 0) for i in range(n)]
    members = ([(i, n + i) for i in range(n)] + [(i, n + (i + v) % n) for i in range(n)]
               + [(i, 2 * n) for i in range(n)] + [(n + i, 2 * n + 1) for i in range(n)]
               + [(2 * n, 2 * n + 1)])
    return np.array(upper + lower + [(0, 0, H + g), (0, 0, -g)]), np.array(members)


def rigidity_matrix(X, M):
    A, D, rows = np.zeros((len(M), X.size)), X[M[:, 0]] - X[M[:, 1]], np.arange(len(M))
    for k in range(3):
        A[rows, 3 * M[:, 0] + k] = D[:, k]
        A[rows, 3 * M[:, 1] + k] = -D[:, k]
    return A


def squared(X, pairs):
    return ((X[pairs[:, 0]] - X[pairs[:, 1]])**2).sum(1)


def rigid_velocities(X):
    columns = []
    for k in range(3):
        shift, axis = np.zeros_like(X), np.zeros(3)
        shift[:, k] = axis[k] = 1
        columns += [shift.ravel(), np.cross(axis, X).ravel()]
    return np.linalg.qr(np.array(columns).T)[0]


def analyse(n, v, g, H):
    X, M = star(n, v, g, H)
    u, s, vt = np.linalg.svd(rigidity_matrix(X, M))
    rank = int((s > 1e-9 * s[0]).sum())
    stress = u[:, -1] / u[2 * n, -1]                      # the spokes get density 1
    rigid = rigid_velocities(X)
    Z = vt[rank:].T
    q, size, _ = np.linalg.svd(Z - rigid @ (rigid.T @ Z), full_matrices=False)
    motions = q[:, size > 1e-7]
    S = np.zeros((len(X), len(X)))
    for (i, j), w in zip(M, stress):
        S[i, i] += w
        S[j, j] += w
        S[i, j] -= w
        S[j, i] -= w
    Q = motions.T @ np.kron(S, np.eye(3)) @ motions
    values, vectors = np.linalg.eigh((Q + Q.T) / 2)
    return X, M, len(M) - rank, stress, rigid, motions, values, vectors


def report(n, v, g, H):
    X, M, stresses, stress, rigid, motions, values, vectors = analyse(n, v, g, H)
    K = H / abs(g) + copysign(1, g)
    print(f"({n},{v}) g = {g}, H = {H}: P(K) = {P(K, n, v, g):+.2e}, stresses {stresses}, first-order motions "
          f"{motions.shape[1]}, energies {values[0]:+.4f} to {values[-1]:+.4f}")
    assert stresses == 1 and motions.shape[1] == 2 * n and (values[0] < 0) == (P(K, n, v, g) < 0)
    lengths, pairs = squared(X, M), np.array(np.triu_indices(len(X), 1)).T
    for t in (.02, .01, .005):
        if values[0] < 0:
            # Null direction from the lowest and the highest energy, then Newton's method for all lengths.
            k = vectors[:, 0] * sqrt(values[-1]) + vectors[:, -1] * sqrt(-values[0])
            k, plus = k / np.linalg.norm(k), vectors[:, -1]
            gauge = np.vstack([rigid.T, motions.T])
            x, mu = np.zeros(X.size), 0.
            for _ in range(60):
                Y = X + x.reshape(-1, 3)
                F = np.concatenate([squared(Y, M) - lengths,
                                    gauge @ x - np.concatenate([np.zeros(6), t * (k + mu * plus)])])
                last = np.concatenate([np.zeros(len(M) + 6), -t * plus])[:, None]
                J = np.hstack([np.vstack([2 * rigidity_matrix(Y, M), gauge]), last])
                step = np.linalg.lstsq(J, -F, rcond=1e-13)[0]
                x, mu = x + step[:-1], mu + step[-1]
                if np.abs(F).max() < 1e-15:
                    break
            Y = X + x.reshape(-1, 3)
            error = np.abs(squared(Y, M) - lengths).max()
            change = np.abs(squared(Y, pairs) - squared(X, pairs)).max()
            print(f"   t = {t}: squared lengths kept to {error:.1e}, another squared distance changes by {change:.5f}")
            assert error < 1e-14 and change > .5 * t
        else:
            best = np.inf
            for start in range(20):
                if start == 0:
                    k = vectors[:, 0]
                elif start < 10:
                    k = rng.normal(size=2 * n)
                else:
                    k = vectors[:, :4] @ rng.normal(size=4)
                x = t * (motions @ k) / np.linalg.norm(k)
                for _ in range(60):
                    Y = X + x.reshape(-1, 3)
                    r, part = squared(Y, M) - lengths, motions.T @ x
                    F = np.concatenate([r, rigid.T @ x, [(part @ part - t * t) / t]])
                    J = np.vstack([2 * rigidity_matrix(Y, M), rigid.T, 2 * (motions @ part)[None] / t])
                    step = np.linalg.lstsq(J, -F, rcond=1e-9)[0]
                    x = x + step * min(1, t / np.linalg.norm(step))
                best = min(best, np.linalg.norm(r))
            print(f"   t = {t}: no shape found, least length error / t^2 = {best / t**2:.5f}")
            assert best / t**2 > values[0] / np.linalg.norm(stress)


if __name__ == "__main__":
    print("Heights with P(K) < 0")
    for case in [(4, 1, -.21, .455), (4, 1, -.21, .55), (4, 1, -.21, .6), (5, 1, -.1, .35), (5, 1, .05, .3),
                 (7, 2, .05, .2), (9, 2, .1, .3), (16, 3, -.1, .5), (28, 1, .734, .13), (28, 1, .734, 2.5)]:
        report(*case)
    print("Heights with P(K) > 0")
    for case in [(4, 1, -.21, .44), (4, 1, -.21, .62), (5, 1, -.1, 1.5), (7, 2, .05, 1.2),
                 (28, 1, .734, .05), (28, 1, .734, 1.), (28, 1, .734, 3.2)]:
        report(*case)
    total = 0
    for n in range(3, 17):
        for v in range(1, n // 2 + 1):
            if gcd(n, v) > 1:
                continue
            for _ in range(8):
                g = float(rng.choice([-1, 1]) * exp(rng.uniform(log(.03), log(3))))
                K = 1 + exp(rng.uniform(log(.02), log(30)))
                _, _, stresses, _, _, motions, values, _ = analyse(n, v, g, abs(g) * (K - copysign(1, g)))
                assert stresses == 1 and motions.shape[1] == 2 * n
                assert (values[0] < 0) == (P(K, n, v, g) < 0) and values[-1] > 0
                total += 1
    print(f"{total} random stars with 3 to 16 points per ring: one stress, 2n first-order motions, and the "
          "least energy has the sign of P(K) every time")
