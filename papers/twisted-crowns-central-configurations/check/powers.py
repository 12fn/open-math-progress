"""Items 2 to 4 of the conjecture for other force laws 1/r^(p+1), on a grid in floating point: evidence only. Needs NumPy."""
import numpy as np

POWERS = (0.01, 0.1, 0.25, 0.5, 0.75, 1, 1.5, 2, 3, 4, 5, 6, 8, 10, 15, 20)


def signs(n, p):
    x, q = np.pi / n, 1 + p / 2
    t = (2 * np.arange(1, n + 1) - 1) * x
    z, s2 = np.cos(t), np.sin(t) ** 2
    S = 0.5 * np.sum((2 * np.sin(np.arange(1, n) * x)) ** (-p))
    a = np.unique(np.concatenate([np.linspace(0.001, 1, 2000), 1 - np.linspace(0, min(0.999, 30 / n), 3000)]))
    d = (a[:, None] - z) ** 2 + s2
    g = d ** (-q)
    A, T = (z * g).sum(1), (s2 * g / d).sum(1)
    C2, E = ((a[:, None] - z) * g).sum(1), ((1 - a[:, None] * z) * g).sum(1)
    M = p * a * A - ((p + 2) * a * a * T - a * A)
    N, D = S * a ** (p + 2) - a ** (p + 1) * C2, S - a ** (p + 2) * E
    dN, dD = a ** (p - 1) * (2 * q * S * a * a + M), -a ** (p + 1) * (2 * q * E + M)
    zeros = [int(np.sum((f[1:] > 0) != (f[:-1] > 0))) for f in (N, D)]
    w, z1 = a[np.argmax(D <= 0)], a[np.argmax(N < 0)]
    same = N * D > 0
    return zeros == [1, 1], bool(w < z1), bool(np.all((dN * D - N * dD)[same] > 0))


def main():
    for n in range(3, 61):
        for p in POWERS:
            one, order, up = signs(n, p)
            if not one or order != (n > 3) or up != (n > 3):
                raise SystemExit(f"FAILED: n = {n}, p = {p}: {one} {order} {up}")
    print(f"p in {POWERS}")
    print("n = 3..60: exactly one zero each of N and D in (0,1)")
    print("n = 4..60: 1/z2 < z1, and H increases on the admissible set. For n = 3 both fail for each of these p")
    print("POWERS: AS STATED")


if __name__ == "__main__":
    main()
