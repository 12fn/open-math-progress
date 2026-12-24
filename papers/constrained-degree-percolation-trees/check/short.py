"""The critical time in a few lines: solve three equations until R = 0 (Corollary 7 of the paper). Floating point."""
from math import comb


def scaled(d, k, n=4000):
    "d * t_c(T_d, k) for 3 <= k <= d + 1"
    low = lambda m, j, p: sum(comb(m, i) * p**i * (1 - p) ** (m - i) for i in range(j + 1))

    def slope(y, P, R):
        h = low(d - 1, k - 2, y / d)
        return low(d, k - 1, y / d), R + h * P, -h * (R + h * P)

    s, x, z = 1.28 / n, 0.0, (0.0, 0.0, 1.0)
    while z[2] > 0:
        middle = [a + s / 2 * b for a, b in zip(z, slope(*z))]
        old, x, z = z[2], x + s, [a + s * b for a, b in zip(z, slope(*middle))]
    return x + s * z[2] / (old - z[2])


if __name__ == "__main__":
    for d in range(3, 11):
        print(d, *(f"{scaled(d, k):.5f}" for k in range(3, min(d + 1, 6) + 1)))
