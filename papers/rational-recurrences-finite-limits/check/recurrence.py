"""The recurrence and the quantities of the paper, for exact fractions or for decimals. Standard library only."""


def f(p, x, y):
    """Next term after x (current) and y (previous). p = (alpha, beta, gamma, A, B, C)."""
    al, be, ga, A, B, C = p
    return (al + be * x * y + ga * y) / (A + B * x * y + C * y)


def rand(r, zero=0.0, power=(1, 1, 2, 3)):
    """A random positive fraction, or 0 with probability zero."""
    from fractions import Fraction
    if r.random() < zero:
        return Fraction(0)
    return Fraction(r.randint(1, 60), r.randint(1, 60)) ** r.choice(power)


# the nine equations: conjecture -> (equation number, parameters from three free positive numbers u, v, w)
NINE = {
    "2.3": (13, lambda u, v, w: (u, 1, 0, 0, 1, v)),
    "4.3": (15, lambda u, v, w: (u, 0, 1, 0, v, 1)),
    "7.1": (18, lambda u, v, w: (u, 0, 0, 1, 1, v)),
    "13.1": (24, lambda u, v, w: (u, v, 0, 1, w, 1)),
    "14.1": (25, lambda u, v, w: (u, 0, v, 1, w, 1)),
    "15.1": (26, lambda u, v, w: (0, u, v, 1, w, 1)),
    "16.1": (27, lambda u, v, w: (u, v, 1, w, 1, 0)),
    "18.1": (29, lambda u, v, w: (u, v, 1, 0, w, 1)),
    "19.1": (30, lambda u, v, w: (u, v, 1, w, w / 3 + 1 / u, 1)),
}
