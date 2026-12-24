"""Exact checks of the identities in the paper. Polynomials with coefficients in Q(sqrt 3), modulo sin^2 + cos^2 = 1."""
from fractions import Fraction as Fr

NAMES = ("c", "s", "v", "C", "k", "l", "p", "q")   # c = cos w, s = sin w


class Pol:
    def __init__(self, terms=None):
        self.t = {}
        for e, (x, y) in (terms or {}).items():
            i = NAMES.index("s")
            if e[i] >= 2:                                   # s^2 = 1 - c^2
                low = e[:i] + (e[i] - 2,) + e[i + 1:]
                more = Pol({low: (x, y), (low[0] + 2,) + low[1:]: (-x, -y)}).t
            else:
                more = {e: (x, y)}
            for f, (a, b) in more.items():
                g, h = self.t.get(f, (0, 0))
                self.t[f] = (g + a, h + b)
        self.t = {e: z for e, z in self.t.items() if z != (0, 0)}

    def __add__(self, o):
        o, r = pol(o), Pol()
        for part in (self.t, o.t):
            for e, (a, b) in part.items():
                g, h = r.t.get(e, (0, 0))
                r.t[e] = (g + a, h + b)
        return Pol(r.t)

    def __mul__(self, o):
        r = Pol()
        for e, (a, b) in self.t.items():
            for f, (g, h) in pol(o).t.items():
                r = r + Pol({tuple(x + y for x, y in zip(e, f)): (a * g + 3 * b * h, a * h + b * g)})
        return r

    __radd__, __rmul__ = __add__, __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, o):
        return self + -pol(o)

    def __rsub__(self, o):
        return pol(o) - self

    def __pow__(self, n):
        return pol(1) if n == 0 else self * self ** (n - 1)

    def d(self, name):
        i, r = NAMES.index(name), Pol()
        for e, (a, b) in self.t.items():
            if e[i]:
                r = r + Pol({e[:i] + (e[i] - 1,) + e[i + 1:]: (a * e[i], b * e[i])})
        return r


def pol(x):
    return x if isinstance(x, Pol) else Pol({(0,) * len(NAMES): (Fr(x), Fr(0))})


def var(name):
    return Pol({tuple(int(n == name) for n in NAMES): (Fr(1), Fr(0))})


c, s, v, C, k, l, p, q = map(var, NAMES)
R3 = Pol({(0,) * len(NAMES): (Fr(0), Fr(1))})          # sqrt 3
T3 = R3 * Fr(1, 3)                                     # 1 / sqrt 3
half = Fr(1, 2)


def f(u, cw=c, sw=s):
    """Squared distance from (u, v) to (cos w, sin w)/2."""
    return (u - half * cw) ** 2 + (v - half * sw) ** 2


def identities():
    C1, k1 = half * c + half * R3 * s, T3 * (2 * s - v)
    X = 2 * C - k
    P = (X - c) ** 2 + (v - s) ** 2 - (k ** 2 + v ** 2)
    J = 4 * C - 2 * c
    out = [
        ("(9): f(C1, w) = 3/4 (k1^2 + v^2)", f(C1) - Fr(3, 4) * (k1 ** 2 + v ** 2)),
        ("(9): 2 C1 - k1 = cos w + (sin w + v)/sqrt3", 2 * C1 - k1 - (c + T3 * (s + v))),
        ("P in terms of C, k, w, v", P - (1 + 4 * C ** 2 - 4 * C * k + (2 * k - 4 * C) * c - 2 * v * s)),
        ("level curve: df/dC = J/2", f(C).d("C") - half * J),
        ("dP/dC along the level curve", (3 * k * P.d("C") + J * P.d("k")) + (J - 3 * k) ** 2 + 3 * k ** 2),
        ("P = 0 at (C1, k1)", (2 * C1 - k1 - c) ** 2 + (v - s) ** 2 - (k1 ** 2 + v ** 2)),
        # Lemma on the angles; here c, s are cosine and sine of the angle u at b
        ("numerator of dt/du", (l - c) * c - s ** 2 - (l * c - 1)),
        ("derivative of 2t + u", 2 * (l * c - 1) + (1 + l ** 2 - 2 * l * c) - (l ** 2 - 1)),
        # d/dq of (p^2 + q^2 - l^2)/(2 p q) is (q^2 + l^2 - p^2)/(2 p q^2); multiply by 2 p q^2
        ("derivative of cos g", q * (p ** 2 + q ** 2 - l ** 2).d("q") - (p ** 2 + q ** 2 - l ** 2) - (q ** 2 + l ** 2 - p ** 2)),
        # median: apex (v, s'), base from (0,0) to (l,0); here k is the height of the apex
        ("length of a median", (v - half * l) ** 2 + k ** 2 - half * (v ** 2 + k ** 2 + (v - l) ** 2 + k ** 2) + Fr(1, 4) * l ** 2),
    ]
    # x-coordinate of the test point for w = 60 + A: c, s are now cosine and sine of A
    cS, sS = half * c - half * R3 * s, half * R3 * c + half * s
    out += [
        ("cos S + sin S/sqrt3 = (2/sqrt3) sin(60 - A)", cS + T3 * sS - 2 * T3 * (half * R3 * c - half * s)),
        ("cos A + sin A/sqrt3 = (2/sqrt3) sin(60 + A)", c + T3 * s - 2 * T3 * sS),
    ]
    return out


def constants():
    """Exact comparisons of the numbers in the proof; squares replace square roots."""
    return [
        ("(F/3 - 1/4)^2/F = 1/9 at F = 9/4", (Fr(9, 4) / 3 - Fr(1, 4)) ** 2 / Fr(9, 4) == Fr(1, 9)),
        ("1/0.94 > 3/(2 sqrt2)", (1 / Fr(94, 100)) ** 2 > Fr(9, 8)),
        ("0.94 sqrt2 > 1.3", 2 * Fr(94, 100) ** 2 > Fr(13, 10) ** 2),
        ("sqrt(0.94^2 - 3/4) > 0.36", Fr(94, 100) ** 2 - Fr(3, 4) > Fr(36, 100) ** 2),
        ("sqrt3/2 + 0.36 sqrt2 > 1.3", Fr(3, 4) > Fr(866, 1000) ** 2 and 2 * Fr(36, 100) ** 2 > Fr(50, 100) ** 2 and Fr(1366, 1000) > Fr(13, 10)),
        ("K/4 + 1/(4K) = 1/sqrt3 at K = sqrt3", (R3 * Fr(1, 4) + T3 * Fr(1, 4) - T3).t == {}),
        ("cos 54 > 1/sqrt3, from cos^2 54 = (5 - sqrt5)/8", Fr(49) > 9 * 5),
        ("2 sin 27 >= 2 (27/30) sin 30 = 0.9 > sqrt3/2", Fr(9, 10) ** 2 > Fr(3, 4)),
    ]
