import numpy as np
from scipy.optimize import root


# s-d,-s-d and ±a+d*b,y±d*c and d*e,h
def pts(u, d):
    s, a, y, h, b, c, e, w = u
    return np.array(
        [[s - d, 0], [-s - d, 0]]
        + [[i * a + d * b, j * (y + i * d * c)] for i in [1, -1] for j in [1, -1]]
        + [[d * e, j * h] for j in [1, -1]]
    )


def solve(u, d, show=False):
    p = pts(u, d)
    U = 1 + (p * p).sum(axis=1)
    r = p[:, None, :] - p
    g = p * (7 / U + 4 * u[-1] / U**2)[:, None] - (
        r / ((r * r).sum(axis=2) + np.eye(8))[:, :, None]
    ).sum(axis=1)
    if show:
        return (2 / U - 1).sum(), 2 / U - 1
    return np.array(
        [
            g[0, 0] - g[1, 0],
            g[2, 0] - g[4, 0],
            g[2, 1] + g[4, 1],
            g[6, 1],
            (g[2, 0] + g[4, 0]) / d,
            (g[2, 1] - g[4, 1]) / d,
            g[6, 0] / d,
            (g[0, 0] + g[1, 0]) / d,
        ]
    )


if __name__ == "__main__":
    u = [0.493, 0.65, 0.7, 0.25, 0.7, -0.5, -0.7, 1.92]
    print(pts(u, 0.167))
    for d in np.arange(0.167, -0.001, -0.005):
        z = root(solve, u, args=(d,), tol=1e-11)
        u = z.x
        print(
            round(d, 4),
            np.round(u, 5),
            round(solve(u, d, True)[0], 7),
            np.linalg.norm(z.fun),
        )
