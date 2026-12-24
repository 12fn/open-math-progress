"""Tests of Theorem 2 in floating point (tests, not a part of the proof).
1. The pull on one vertex of the prism and of the antiprism with equal edges, computed directly for many n and exponents.
2. The two steps of the proof: the function Delta changes its sign at most once, and the first moments are ordered.
3. Two exponents above 4 for which other prisms and antiprisms are central."""
import numpy as np

SIGMA = [-60, -20, -8, -4, -3, -2, -1, -0.5, -0.01, 0, 0.01, 0.5, 1, 1.5, 1.9, 2.1, 2.5, 3, 3.5, 3.9, 4]


def vertices(n, anti):
    "circumradius 1, all edges 2 sin(pi/n)"
    x, k = np.pi / n, np.arange(n)
    edge = 2 * np.sin(x)
    h = np.sqrt(edge**2 - (2 - 2 * np.cos(x))) if anti else edge
    t = 2 * x * k + (x if anti else 0)
    return np.r_[np.c_[np.cos(2 * x * k), np.sin(2 * x * k), 0 * k + h / 2], np.c_[np.cos(t), np.sin(t), 0 * k - h / 2]]


def sideways(V, sigma):
    "vertical part minus the part that a radial pull would have, divided by the sum of the sizes of all pulls"
    d = V[1:] - V[0]
    D = (d**2).sum(1)
    w = (D / D.min())**(sigma / 2 - 1)
    f = (d * w[:, None]).sum(0)
    return -(f[2] / V[0][2] - f[0] / V[0][0]) * V[0][2] / (np.sqrt(D) * w).sum()


for anti, first in ((False, 5), (True, 4)):
    central, least = [], np.inf
    for n in list(range(3, 400)) + [1000, 3000]:
        V = vertices(n, anti)
        z = np.array([sideways(V, s) * (1 if s < 2 else -1) for s in SIGMA])
        if abs(z).max() < 1e-12:
            central.append(n)
        else:
            assert (z > 0).all() if n >= first else (z < 0).all(), (n, z)
            least = min(least, abs(z).min() * n * n)
    assert central == ([3] if anti else [4]) and least > 0.01
    for n in range(first, 1200):
        x, k = np.pi / n, np.arange(n)
        c = np.cos(2 * x * k)
        up, shift = (np.cos((2 * k + 1) * x), np.cos(x) - np.cos(2 * x)) if anti else (c, 1 - np.cos(2 * x))
        t, w = np.r_[up - shift, c], np.r_[1 + up, c - 1]
        order = np.argsort(-t)
        t, w = t[order], w[order]
        delta = np.cumsum(w)[:-1][t[:-1] - t[1:] > 1e-11]
        s = np.sign(delta[abs(delta) > 1e-8])
        assert s[0] == 1 and (np.diff(s) != 0).sum() <= 1 and (t * w).sum() > 0, n
    print(f"{'antiprism' if anti else 'prism'}: central for the {len(SIGMA)} exponents only for n = {central[0]}; one sign for all other n up to 399 and n = 1000, 3000; both steps of the proof hold for n < 1200")

# exponents above 4, where Theorem 2 says nothing: two examples
for n, anti, lo, hi in ((5, False, 10, 20), (4, True, 10, 20)):
    V = vertices(n, anti)
    assert sideways(V, lo) * sideways(V, hi) < 0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if sideways(V, mid) * sideways(V, hi) > 0 else (mid, hi)
    print(f"{'square antiprism' if anti else 'pentagonal prism'}: central near sigma = {lo:.2f}")
print("prisms.py: all tests passed")
