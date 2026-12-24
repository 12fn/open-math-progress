"""A direct count from the forces on the 2n bodies. Floating point: evidence, not a proof.
It does not use the functions N, D, H of the paper or the symmetry a -> 1/a. Needs NumPy."""
import numpy as np


def balance(n):
    """Pull towards the centre, divided by the distance from the centre, at one body of each ring:
    ring A (mass 1, radius 1): p + m q(a);  ring B (mass m, radius a): m p/a^3 + r(a)."""
    A = np.exp(2j * np.pi * np.arange(n) / n)
    B = np.exp(1j * np.pi * (2 * np.arange(n) + 1) / n)
    own = np.sum((1 - A[1:]) / abs(1 - A[1:]) ** 3)

    def f(a):
        a = np.atleast_1d(np.asarray(a, dtype=float))[:, None]
        q = np.sum((1 - a * B) / abs(1 - a * B) ** 3, axis=1)
        b = a * B[0]
        r = np.sum((b - A) / abs(b - A) ** 3, axis=1) / b[:, 0]
        if max(abs(own.imag), np.max(abs(q.imag) / abs(q)), np.max(abs(r.imag) / (1 + abs(r)))) > 1e-9:
            raise SystemExit("the forces are not radial")
        return own.real, q.real, r.real
    return f


def solutions(n, m):
    f = balance(n)

    def g(a):
        a = np.atleast_1d(a)
        p, q, r = f(a)
        return (p + m * q) - (m * p / a**3 + r)
    t = np.concatenate([np.linspace(-3, 3, 6000), np.logspace(-7, 0, 3000), -np.logspace(-7, 0, 3000)])
    a = np.unique(np.exp(t))
    v = g(a)
    out = []
    for i in np.nonzero(v[1:] * v[:-1] < 0)[0]:
        lo, hi, s = a[i], a[i + 1], v[i] > 0
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if (g(mid)[0] > 0) == s else (lo, mid)
        out.append(lo)
    return out


def main():
    masses = (0.01, 0.2, 0.5, 0.9, 1.0, 1.1, 2.0, 5.0, 40.0)
    cases = 0
    for n in (4, 5, 6, 7, 8, 10, 13, 20, 35, 50):
        for m in masses:
            s = solutions(n, m)
            c = np.cos(np.pi / n)
            convex = sum(c <= a <= 1 / c for a in s)
            if len(s) != 3 or (n >= 5 and convex != 1):
                raise SystemExit(f"FAILED: n = {n}, m = {m}: {s}")
            cases += 1
    print(f"n = 4..50, mass ratios 0.01..40: {cases} cases, always 3 radii; for n >= 5 exactly one of them is convex")
    print("three cases with n = 3 (the count is not always 3 there, Barrabes and Cors, Theorem 2):")
    for m, k in ((1.0005, 3), (2.0, 1), (40.0, 3)):
        s = solutions(3, m)
        if len(s) != k:
            raise SystemExit("FAILED: n = 3")
        print(f"  n = 3, m = {m}: {k} radii")
    s = solutions(4, 1.0)
    print("n = 4, m = 1:", " ".join(f"{a:.10f}" for a in s))
    if abs(s[0] - 0.5861626983) > 6e-11:
        raise SystemExit("FAILED: comparison with the public value 0.5861626983")
    print("the example of the paper, n = 5, m = 2: radius a, and pull/distance for ring A and for ring B")
    p, q, r = balance(5)(solutions(5, 2.0))
    for a, qa, ra in zip(solutions(5, 2.0), q, r):
        print(f"  a = {a:.6f}   A: {p + 2 * qa:.6f}   B: {2 * p / a**3 + ra:.6f}")
    print("FORCES: ALL CASES AS STATED")


if __name__ == "__main__":
    main()
