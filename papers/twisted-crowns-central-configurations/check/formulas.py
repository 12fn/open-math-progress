"""Tests of the formulas and estimates of the paper, for several force laws 1/r^(p+1). Floating point: evidence, not a proof.
Derivatives are taken numerically from the definitions. Three wrong versions must fail. Needs mpmath."""
from mpmath import mp, mpf, pi, cos, sin, log, diff, quad, rf, exp

mp.dps = 30
COUNT = 0


def need(ok, text):
    global COUNT
    if not ok:
        raise SystemExit("FAILED: " + text)
    COUNT += 1


def close(a, b, tol=mpf(10) ** -9):
    return abs(a - b) < tol * (1 + abs(b))


class Law:
    "n bodies, force 1/r^(p+1), q = 1 + p/2"

    def __init__(self, n, p):
        self.n, self.p, self.q, self.x = n, mpf(p), 1 + mpf(p) / 2, pi / n
        self.t = [(2 * j - 1) * self.x for j in range(1, n + 1)]
        self.z = [cos(t) for t in self.t]
        self.S = sum((2 * sin(k * self.x)) ** (-self.p) for k in range(1, n)) / 2

    def d(self, a):
        return [1 + a * a - 2 * a * z for z in self.z]

    def phi(self, a, theta):
        return sum((1 + a * a - 2 * a * cos(theta - 2 * pi * j / self.n)) ** (-self.p / 2) for j in range(self.n))

    def C2(self, a):
        return sum((a - z) * d ** (-self.q) for z, d in zip(self.z, self.d(a)))

    def E(self, a):
        return sum((1 - a * z) * d ** (-self.q) for z, d in zip(self.z, self.d(a)))

    def A(self, a):
        return sum(z * d ** (-self.q) for z, d in zip(self.z, self.d(a)))

    def T(self, a):
        return sum((1 - z * z) * d ** (-self.q - 1) for z, d in zip(self.z, self.d(a)))

    def U(self, a):
        return self.p * (self.p + 2) * a * a * self.T(a) - self.p * a * self.A(a)

    def M(self, a):
        return self.p * a * self.A(a) - self.U(a) / self.p

    def F(self, a):
        return self.S * a - self.C2(a)

    def N(self, a):
        return self.S * a ** (self.p + 2) - a ** (self.p + 1) * self.C2(a)

    def D(self, a):
        return self.S - a ** (self.p + 2) * self.E(a)


def simplex(L, a):
    "the integral J(y) for n = 3 and n = 4"
    c = L.z[0]
    y = 2 * a / (1 + a * a - 2 * a * c)
    e = -(L.n + L.p / 2)
    dl = [c - z for z in L.z[1:-1]]
    if L.n == 3:
        return quad(lambda v: (1 - v / y) * (1 + dl[0] * v) ** e, [0, y])
    with mp.workdps(15):
        return quad(lambda u: quad(lambda v: (1 - (u + v) / y) * (1 + dl[0] * u + dl[1] * v) ** e, [0, y - u]), [0, y])


def formulas():
    wrong = 0
    for n in (3, 4, 5, 8):
        for p in ("0.3", "1", "3", "8"):
            L = Law(n, p)
            p, q, c = L.p, L.q, cos(L.x)
            for a in (mpf("0.35"), mpf("0.8"), mpf("0.97")):
                need(close(L.N(a), a ** (p + 1) * L.F(a)) and close(L.D(a), a * L.F(1 / a)), "N and D")
                need(close(diff(lambda t: L.phi(a, t), L.x, 2), L.U(a)), "U")
                need(close(a * diff(L.E, a), L.M(a)), "aE' = M")
                need(close(diff(L.N, a), a ** (p - 1) * (2 * q * L.S * a * a + L.M(a))), "N'")
                need(close(diff(L.D, a), -a ** (p + 1) * (2 * q * L.E(a) + L.M(a))), "D'")
                wrong += not close(diff(L.D, a), -a ** (p + 1) * (2 * q * L.E(a) - L.M(a)))
                if n < 5:
                    dl = 1 + a * a - 2 * a * c
                    v = n * n * rf(p / 2, n) * mpf(2) ** (3 - n) * a * a * dl ** (-q - 1) * simplex(L, a)
                    need(close(v, L.U(a), mpf(10) ** -8), "the simplex integral")
                    wrong += not close(2 * v, L.U(a), mpf(10) ** -8)
            left = sum(d ** (-q - 1) * (1 - z * z + (p + 1) * (c - z) * (1 / c - z)) for z, d in zip(L.z, L.d(c)))
            need(close(left, -L.M(c) / c**2), "the identity for -M(c)/c^2")
            wrong += not close(left + 2 * sin(L.x) ** (-p - 2), -L.M(c) / c**2)
            need(left > 2 * q * L.S / cos(L.x / 2) ** (p + 4), "(P2)")
            need(L.E(mpf(1)) - L.S >= (2 * sin(L.x / 2)) ** (-p) / 2, "(P1)")
    need(wrong == 48 + 24 + 16, "the wrong versions must fail in every case")
    print(f"formulas for n = 3, 4, 5, 8 and p = 0.3, 1, 3, 8: {COUNT} tests pass, {wrong} tests of wrong versions fail as they should")


def estimates():
    before = COUNT
    for n in list(range(5, 41)) + [69, 70, 71, 100, 200, 400, 800]:
        L = Law(n, 1)
        x, c, s, S = L.x, cos(L.x), sin(L.x), L.S
        E1, l = L.E(mpf(1)), log(4 * n / pi)
        need(n / (2 * pi) <= E1 - S <= log(2) / x + 1 / (2 * pi), "bounds for E(1) - S")
        need(S <= n * l / (2 * pi), "bound for S")
        if n >= 10:
            need(1 / x - (E1 - S) > s * s * S + (1 / mp.sqrt(c) - 1) * E1 and L.N(c) > 0, "N(c) > 0")
        if n >= 13:
            need(-(3 * L.E(c) + L.M(c)) >= (2 - 8 * s * s) / s**3 - mpf("8.1") * n > 0, "3E(c) + M(c) < 0")
        if n >= 70:
            b = 1 - mpf(4) / n
            need(L.M(b) > mpf("0.0085") * n**3 and b**3 * E1 >= S, "the point b = 1 - 4/n")
    print(f"estimates of Section 6 for 43 values of n up to 800: {COUNT - before} tests pass")


def logarithmic():
    "force 1/r (p = 0): F(a) = (n-1)a/2 - n a^(n-1)/(1+a^n)"
    before = COUNT
    for n in (3, 4, 5, 9):
        for a in (mpf("0.4"), mpf(1), mpf("1.7")):
            C2 = sum((a - cos((2 * j - 1) * pi / n)) / (1 + a * a - 2 * a * cos((2 * j - 1) * pi / n)) for j in range(1, n + 1))
            need(close(C2, n * a ** (n - 1) / (1 + a**n)), "force 1/r")
    print(f"the closed form for the force 1/r: {COUNT - before} tests pass")


if __name__ == "__main__":
    formulas()
    estimates()
    logarithmic()
    print("FORMULAS: ALL TESTS PASS")
