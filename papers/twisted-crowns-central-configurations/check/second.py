"""A second program for the finite part of the proof, with the same outline as certificate.py. Standard library only.
Here an interval is a pair of double precision numbers, moved outward by one step after every operation.
Sine and cosine come from rational power series. The sums run over all n masses. The radii rho are searched, not copied."""
import math
from fractions import Fraction as Q


def down(v):
    return math.nextafter(v, -math.inf)


def up(v):
    return math.nextafter(v, math.inf)


class J:
    __slots__ = ("l", "h")

    def __init__(self, l, h):
        if not l <= h:
            raise ValueError("empty interval or NaN")
        self.l, self.h = l, h

    def __add__(self, o):
        o = to(o)
        return J(down(self.l + o.l), up(self.h + o.h))

    __radd__ = __add__

    def __neg__(self):
        return J(-self.h, -self.l)

    def __sub__(self, o):
        return self + (-to(o))

    def __rsub__(self, o):
        return to(o) - self

    def __mul__(self, o):
        o = to(o)
        p = (self.l * o.l, self.l * o.h, self.h * o.l, self.h * o.h)
        return J(down(min(p)), up(max(p)))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = to(o)
        if o.l <= 0:
            raise ZeroDivisionError("divisor not positive")
        p = (self.l / o.l, self.l / o.h, self.h / o.l, self.h / o.h)
        return J(down(min(p)), up(max(p)))

    def __rtruediv__(self, o):
        return to(o) / self


def to(x):
    "small integers are exact; a fraction is rounded outward"
    if isinstance(x, J):
        return x
    if isinstance(x, int):
        return J(float(x), float(x))
    return J(down(float(x)), up(float(x)))


def sq(x):
    if x.l >= 0:
        return J(max(0.0, down(x.l * x.l)), up(x.h * x.h))
    if x.h <= 0:
        return sq(-x)
    return J(0.0, up(max(x.l * x.l, x.h * x.h)))


def root(x):
    return J(max(0.0, down(math.sqrt(x.l))), up(math.sqrt(x.h)))


def machin():
    "pi = 16 arctan(1/5) - 4 arctan(1/239), with an error below 10^-50"
    def at(q):
        return sum(Q((-1) ** k, (2 * k + 1) * q ** (2 * k + 1)) for k in range(40))
    return 16 * at(5) - 4 * at(239)


PI = machin()
GRID = 1 << 160


def cos_sin(f):
    "enclosures of cos(f pi) and sin(f pi) for a fraction 0 <= f <= 1"
    if f > Q(1, 2):
        c, s = cos_sin(1 - f)
        return -c, s
    t = Q(round(PI * f * GRID), GRID)
    out = []
    for start in (0, 1):
        term, total, k = (Q(1) if start == 0 else t), Q(0), start
        sign = 1
        while abs(term) > Q(1, 1 << 150):
            total += sign * term
            term = Q(round(term * t * t / ((k + 1) * (k + 2)) * GRID), GRID)
            sign, k = -sign, k + 2
        e = Q(1, 1 << 130)                                  # far above all rounding and truncation errors
        out.append(J(to(total - e).l, to(total + e).h))
    return out


class Crown:
    def __init__(self, n):
        self.n = n
        self.p = [cos_sin(Q(min(2 * j - 1, 2 * n - 2 * j + 1), n)) for j in range(1, n + 1)]
        self.c = self.p[0][0]
        s = to(0)
        for k in range(1, n):
            s = s + 1 / cos_sin(Q(k, n))[1]
        self.S = s * to(Q(1, 4))

    def at(self, a):
        "From the forces: C2 = sum (a - z)/d^(3/2), E = sum (1 - az)/d^(3/2), and their derivatives"
        S = self.S
        C2 = E = dC2 = dE = to(0)
        for z, s in self.p:
            u, s2 = a - z, sq(s)
            d = sq(u) + s2
            r = root(d)
            d3 = d * r
            d5 = d3 * d
            C2 = C2 + u / d3
            dC2 = dC2 + (s2 - 2 * sq(u)) / d5               # derivative of u/d^(3/2)
            v = 1 - a * z
            E = E + v / d3
            dE = dE - (z * d + 3 * v * u) / d5              # derivative of v/d^(3/2)
        a2 = sq(a)
        N = S * a2 * a - a2 * C2
        D = S - a2 * a * E
        dN = 3 * S * a2 - 2 * a * C2 - a2 * dC2
        dD = -(3 * a2 * E + a2 * a * dE)
        return N, D, dN, dD


COUNT = 0


def need(ok, text):
    global COUNT
    if not ok:
        raise SystemExit("NOT PROVED: " + text)
    COUNT += 1


def boxes(crown):
    "number of boxes of [1/20, 1] on which N'D - ND' > 0"
    todo, k = [(Q(1, 20), Q(1))], 0
    while todo:
        u, v = todo.pop()
        N, D, dN, dD = crown.at(J(to(u).l, to(v).h))
        if (dN * D - N * dD).l > 0:
            k += 1
            continue
        if v - u < Q(1, 10**6):
            raise SystemExit("NOT PROVED: W > 0")
        m = (u + v) / 2
        todo += [(m, v), (u, m)]
    return k


def main():
    for n in (4, 5, 6):
        crown = Crown(n)
        N, D, dN, dD = crown.at(to(Q(1, 20)))
        need(dN.l > 0 and dD.h < 0, f"signs at 1/20, n = {n}")
        rho = None
        for k in range(20, 100):
            N, D, dN, dD = crown.at(to(Q(k, 100)))
            if D.h < 0 < N.l:
                rho = k
                break
        need(rho is not None, f"order of the zeros, n = {n}")
        k = boxes(crown)
        need(k > 0, f"W, n = {n}")
        print(f"(C1) n={n}: N' > 0 > D' at 1/20; D < 0 < N at {rho}/100; W > 0 on [1/20,1] ({k} boxes)")
    for n in range(5, 131):
        crown = Crown(n)
        N, D, dN, dD = crown.at(crown.c)
        need(N.l > 0, f"N(c) > 0, n = {n}")
        if n < 7:
            continue
        need(dD.l > 0, f"D'(c) > 0, n = {n}")
        rho = None
        for k in range(1, 20 * n):
            r = 1 - Q(k, 20 * n)
            N, D, dN, dD = crown.at(to(r))
            if dN.l > 0 and D.h < 0:
                rho = r
                break
        need(rho is not None, f"rho, n = {n}")
        if n <= 12 or n in (20, 40, 69, 130):
            print(f"(C2)-(C4) n={n}: N(c) > 0, D'(c) > 0, and N' > 0 > D at rho = {rho}")
    print("(C2) proved for n = 5..130, (C3) and (C4) for n = 7..130")
    N, D, dN, dD = Crown(4).at(Crown(4).c)
    need(N.h < 0, "N(c) < 0 for n = 4")
    N, D, dN, dD = Crown(6).at(Crown(6).c)
    need(dD.h < 0, "D'(c) < 0 for n = 6")
    print("N(c) < 0 for n = 4 and D'(c) < 0 for n = 6, so (C2) and (C3) cannot start earlier")
    print(f"ALL {COUNT} STATEMENTS PROVED")


if __name__ == "__main__":
    main()
