"""The finite part of the proof, in interval arithmetic (paper, Section 7). Standard library only.
An interval is a pair of integers in units of 2^-200. Every operation rounds outward.
The program stops with an error code as soon as one inequality cannot be proved."""
from math import isqrt

B = 200
ONE = 1 << B


class I:
    __slots__ = ("l", "h")

    def __init__(self, l, h):
        if l > h:
            raise ValueError("empty interval")
        self.l, self.h = l, h

    def __add__(self, o):
        o = iv(o)
        return I(self.l + o.l, self.h + o.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, o):
        return self + (-iv(o))

    def __rsub__(self, o):
        return iv(o) - self

    def __mul__(self, o):
        o = iv(o)
        p = (self.l * o.l, self.l * o.h, self.h * o.l, self.h * o.h)
        return I(min(p) >> B, -((-max(p)) >> B))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = iv(o)
        if o.l <= 0:
            raise ZeroDivisionError("divisor not positive")
        return self * I(ONE * ONE // o.h, -((-ONE * ONE) // o.l))

    def __rtruediv__(self, o):
        return iv(o) / self

    def sqrt(self):
        if self.l < 0:
            raise ValueError("square root of a negative number")
        return I(isqrt(self.l << B), isqrt(self.h << B) + 1)


def square(x):
    y = x * x
    return I(0, y.h) if x.l < 0 < x.h else y


def iv(x):
    return x if isinstance(x, I) else I(x * ONE, x * ONE)      # integers are exact


def frac(p, q):
    return I(p * ONE // q, -((-p * ONE) // q))


def hull(a, b):
    return I(min(a.l, b.l), max(a.h, b.h))


def arctan_inverse(m):
    "arctan(1/m), alternating series; the first omitted term is below 2^-200"
    s, k = iv(0), 0
    while True:
        t = frac(1, (2 * k + 1) * m ** (2 * k + 1))
        if t.h <= 1:
            return s + I(-2, 2)
        s = s + t if k % 2 == 0 else s - t
        k += 1


PI = 4 * (4 * arctan_inverse(5) - arctan_inverse(239))


def cosine(u):
    "cosine of an interval in [0, pi]: alternating series at u/4, then cos 2t = 2 cos^2 t - 1 twice"
    v = u / 4
    w, s, t, k = v * v, iv(1), iv(1), 0
    while t.h > 1:
        k += 1
        t = t * w / ((2 * k - 1) * (2 * k))
        s = s - t if k % 2 else s + t
    s = s + I(-2, 2)
    for _ in range(2):
        s = 2 * s * s - 1
    return s


class Ring:
    "The numbers z_j = cos((2j-1) pi/n), with multiplicity, and S = (1/4) sum 1/sin(k pi/n)"

    def __init__(self, n):
        self.z = [(cosine(PI * (2 * j - 1) / n), 2) for j in range(1, n // 2 + 1)]
        if n % 2:
            self.z.append((iv(-1), 1))
        self.c = self.z[0][0]
        s = iv(0)
        for k in range(1, n):
            s = s + 1 / cosine(PI * abs(2 * k - n) / (2 * n))    # sin(k pi/n)
        self.S = s / 4

    def at(self, a):
        "N, D, 3S a^2 + M, 3E + M and W = N'D - ND' at the radius a (a number or an interval)"
        S, a2 = self.S, a * a
        G = A = T = Q = iv(0)
        for z, mult in self.z:
            s2 = 1 - z * z
            d = square(a - z) + s2                 # = 1 + a^2 - 2az, with less overestimation
            r3 = mult / (d * d.sqrt())
            G = G + r3
            A = A + z * r3
            Q = Q + (z - a) * r3
            T = T + s2 * r3 / d
        E = G - a * A
        M = 2 * a * A - 3 * a2 * T
        N = S * a2 * a + a2 * Q
        D = S - a2 * a * E
        n1 = 3 * S * a2 + M
        e3 = 3 * E + M
        return {"N": N, "D": D, "n1": n1, "e3": e3, "W": n1 * D + N * (a2 * e3)}


COUNT = 0


def need(ok, text):
    global COUNT
    if not ok:
        raise SystemExit("NOT PROVED: " + text)
    COUNT += 1


def positive(x):
    return x.l > 0


def negative(x):
    return x.h < 0


def low(x):
    "lower end, rounded down to four decimals"
    return f"{x.l * 10**4 // ONE / 10**4:.4f}"


def high(x):
    "upper end, rounded up to four decimals"
    return f"{-((-x.h * 10**4) // ONE) / 10**4:.4f}"


def cover(ring, lo, hi, den):
    "number of pieces of [lo/den, hi/den] on which W > 0; an error if a piece gets too short"
    todo, pieces = [(frac(lo, den), frac(hi, den))], 0
    while todo:
        u, v = todo.pop()
        if positive(ring.at(hull(u, v))["W"]):
            pieces += 1
            continue
        if v.h - u.l < ONE >> 20:
            raise SystemExit("NOT PROVED: W > 0")
        m = I((u.h + v.l) // 2, (u.h + v.l) // 2)
        todo += [(m, v), (u, m)]
    return pieces


def main():
    if PI.h - PI.l > 1 << 20:
        raise SystemExit("pi is not precise enough")
    print("(C1) n = 4, 5, 6")
    for n, rho in ((4, 65), (5, 63), (6, 70)):
        ring = Ring(n)
        q = ring.at(frac(1, 20))
        need(positive(q["n1"]) and positive(q["e3"]), f"signs at 1/20, n = {n}")
        q = ring.at(frac(rho, 100))
        need(negative(q["D"]) and positive(q["N"]), f"signs at {rho}/100, n = {n}")
        k = cover(ring, 1, 20, 20)
        need(k > 0, f"W, n = {n}")
        print(f"  n={n}: N' > 0 > D' at 1/20;  D < {high(q['D'])}, N > {low(q['N'])} at {rho}/100;  W > 0 on [1/20,1] ({k} pieces)")
    print("(C2) N(c) > 0 for n = 5..9")
    for n in range(5, 10):
        ring = Ring(n)
        v = ring.at(ring.c)["N"]
        need(positive(v), f"N(c) > 0, n = {n}")
        print(f"  n={n}: N(c) > {low(v)}")
    print("(C3) 3E(c) + M(c) < 0 for n = 7..12")
    for n in range(7, 13):
        ring = Ring(n)
        v = ring.at(ring.c)["e3"]
        need(negative(v), f"3E + M < 0, n = {n}")
        print(f"  n={n}: 3E(c) + M(c) < {high(v)}")
    print("(C4) a radius rho with 3S rho^2 + M(rho) > 0 > D(rho) for n = 7..69")
    for n in range(7, 70):
        p, q = (7, 10) if n == 7 else (10 * n - (22 if n < 20 else 25), 10 * n)
        v = Ring(n).at(frac(p, q))
        need(positive(v["n1"]) and negative(v["D"]), f"rho, n = {n}")
        print(f"  n={n}: rho = {p}/{q}: 3S rho^2 + M > {low(v['n1'])}, D < {high(v['D'])}")
    print("statements that are false or not decided must not pass")
    r4, r6 = Ring(4), Ring(6)
    need(negative(r4.at(r4.c)["N"]), "N(c) < 0 for n = 4")
    need(positive(r6.at(r6.c)["e3"]), "3E(c) + M(c) > 0 for n = 6")
    need(not positive(Ring(5).at(frac(9, 10))["N"]), "N(9/10) > 0 must fail for n = 5")
    print("  N(c) < 0 for n = 4;  3E(c) + M(c) > 0 for n = 6;  N(9/10) > 0 is rejected for n = 5")
    print(f"ALL {COUNT} STATEMENTS PROVED")


if __name__ == "__main__":
    main()
