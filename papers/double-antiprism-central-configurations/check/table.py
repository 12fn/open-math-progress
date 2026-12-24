"""The solution for some n: Table 1 of the paper. Floating point. Needs NumPy.
It solves G = Lambda for the height by bisection and E = 0 for the radius by bisection, and compares the result with
the values printed by Corbera and Llibre (Table 1 of their paper), which have six digits.
It also tests the corollary beta^3 <= 0.404/Lambda."""
import numpy as np

SOURCE = {2: (2 ** 0.5, 1), 3: (1.42229, 0.989129), 4: (2 ** 0.5, 1), 5: (1.38904, 0.990101), 6: (1.36331, 0.97153),
          7: (1.34136, 0.951556), 8: (1.32334, 0.93281), 9: (1.30851, 0.916005), 10: (1.29616, 0.901161),
          20: (1.23345, 0.816412), 50: (1.18182, 0.735311), 100: (1.15558, 0.688659), 1000: (1.10482, 0.58228),
          10000: (1.07884, 0.51492), 100000: (1.06309, 0.467138)}


def solve(n):
    # the sums are symmetric; only half of the bodies is needed
    j = np.arange(1, n // 2 + 1)
    c, w = np.cos((2 * j - 1) * np.pi / n), np.full(len(j), 2 / n)      # staggered angles below pi ...
    h = np.sin((2 * j - 1) * np.pi / (2 * n)) ** 2
    if n % 2:                                                           # ... and pi itself if n is odd
        c, h, w = np.append(c, -1.0), np.append(h, 1.0), np.append(w, 1 / n)
    k = np.arange(0, n // 2 + 1)
    s2 = np.sin(np.pi * k / n) ** 2
    v = np.full(len(k), 2 / n)
    v[0] = 1 / n
    if n % 2 == 0:
        v[-1] = 1 / n
    L = float((v[1:] / np.sqrt(s2[1:])).sum()) / 4

    def FG(a, b):
        D = ((1 - a) ** 2 + b * b + 4 * a * h) ** -1.5
        R = (s2 + b * b) ** -1.5
        C, M, Q, P = (w * c * D).sum(), (w * D).sum(), (v * R).sum() / 4, (v * (1 - s2) * R).sum() / 4
        return a ** 3 * (Q - M) + 2 * a * a * C, a * C + P

    def height(a):
        lo, hi = 0.05, 1.2
        for _ in range(42):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if FG(a, mid)[1] > L else (lo, mid)
        return (lo + hi) / 2
    lo, hi = 1.0, 2.44
    for _ in range(36):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if FG(mid, height(mid))[0] < L else (lo, mid)
    a = (lo + hi) / 2
    return a, height(a), L


print("      n   middle radius   height   Lambda")
for n, (a0, b0) in SOURCE.items():
    a, b, L = solve(n)
    print(f"{n:7d}   {a:.7f}   {b:.7f}   {L:.5f}")
    if abs(a - a0) > 6e-6 or abs(b - b0) > 6e-6:
        raise SystemExit("FAILED: differs from the printed value")
    if n >= 3 and not (1 < a < 1 + b * b and b ** 3 <= 0.404 / L):
        raise SystemExit("FAILED: outside the region of the theorem")
print("TABLE: agrees with the printed values")
