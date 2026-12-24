"""The constants of the paper as plain functions of p, in double precision. Standard library only."""
from math import inf


def kappa(p, q=1.0):
    """The p-th power of the lower bound of Cuth and Raunig (Proposition 3.24) for q-metric spaces."""
    P = 2.0 ** p
    return 2 * 2 ** (p / q) / (P * (2 - (2 - P) ** (q / p)) ** (p / q) + 2 * (2 - P))


def constant_metric(p):
    """Theorem 2: the three-point constant for ordinary metric spaces."""
    return max(1.0, kappa(p)) ** (1 / p)


def constant_p_metric(p):
    """Theorem 1: the three-point constant for p-metric spaces."""
    P = 2.0 ** p
    return (4 / (4 + P * (P - 2))) ** (1 / p)


def star(p, masses, lengths, q=1.0):
    """The costs A, B, C of the three plans without a junction, and the cost M through the junction.
    masses = (m1, m2, m3) with sum 0, lengths = arms of the star. The first three are the paths with middle 3, 2, 1."""
    m = [abs(t) ** p for t in masses]
    w = lengths

    def path(i):
        return sum(m[j] * (w[i] ** q + w[j] ** q) ** (p / q) for j in range(3) if j != i)
    return path(2), path(1), path(0), sum(m[j] * w[j] ** p for j in range(3))


if __name__ == "__main__":
    print("  p     p-metric spaces   metric spaces")
    for k in (30, 40, 50, 60, 62, 65, 70, 75, 80, 85, 90, 95):
        print(f"{k / 100:.2f}    {constant_p_metric(k / 100):.5f}           {constant_metric(k / 100):.5f}")
    best, where = -inf, 0
    for k in range(62000, 99999):
        c = constant_metric(k / 1e5)
        if c > best:
            best, where = c, k / 1e5
    print(f"largest value for metric spaces: {best:.5f} at p = {where:.3f}")
