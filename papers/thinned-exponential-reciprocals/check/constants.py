"""Recomputes every constant of the hand proof (Tables 2 and 3 of the paper) with rigorous intervals. Standard library only.

  python3 constants.py            checks all inequalities, then the planted errors
  python3 constants.py tex        prints the rows of the two tables (stored as paper/constants.tex)

A number is enclosed in an interval with rational end points, rounded outwards to multiples of 2^-200. log is computed from
the series of 2 artanh with a bound for the rest, sqrt with integers, e from its series.
"""
import sys
from fractions import Fraction as Fr
from math import isqrt

UNIT = 2**200


class Iv:
    def __init__(self, lo, hi=None):
        lo = Fr(lo)
        hi = lo if hi is None else Fr(hi)
        self.lo, self.hi = Fr((lo * UNIT).__floor__(), UNIT), Fr((hi * UNIT).__ceil__(), UNIT)

    def __add__(self, o):
        o = iv(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + -iv(o)

    def __mul__(self, o):
        o = iv(o)
        p = [a * b for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return Iv(min(p), max(p))

    def __truediv__(self, o):
        o = iv(o)
        if o.lo <= 0:
            raise ArithmeticError("division by an interval that is not positive")
        return self * Iv(1 / o.hi, 1 / o.lo)

    def __pow__(self, n):
        r = iv(1)
        for _ in range(n):
            r = r * self
        return r

    __radd__ = __add__
    __rmul__ = __mul__

    def __rsub__(self, o):
        return iv(o) - self

    def __rtruediv__(self, o):
        return iv(o) / self


def iv(x):
    return x if isinstance(x, Iv) else Iv(Fr(x))


def log_rational(x):
    """Interval for log x, x > 0 rational."""
    k = 0
    while x > Fr(4, 3):
        x, k = x / 2, k + 1
    while x < Fr(2, 3):
        x, k = x * 2, k - 1

    def series(y):                              # log y = 2 (z + z^3/3 + z^5/5 + ...), z = (y-1)/(y+1), |z| <= 1/3
        z = (y - 1) / (y + 1)
        s, p = iv(0), iv(z)
        for n in range(1, 160, 2):
            s, p = s + p / n, p * z * z
        rest = Fr(1, 3**160)
        return 2 * (s + Iv(-rest, rest))
    return series(x) + k * series(Fr(2))


def log(x):
    x = iv(x)
    if x.lo <= 0:
        raise ArithmeticError("log of an interval that is not positive")
    return Iv(log_rational(x.lo).lo, log_rational(x.hi).hi)


def sqrt(n):
    r = isqrt(n * UNIT**2)
    return Iv(Fr(r, UNIT), Fr(r + 1, UNIT))


def euler():
    s, t = Fr(0), Fr(1)
    for n in range(1, 60):
        s, t = s + t, t / n                     # after the loop: s = 1/0! + ... + 1/58!, t = 1/59!
    return Iv(s, s + 2 * t)


E = euler()
W5 = sqrt(5) - 1
N = 600
P = N + 1


def a(y):
    y = iv(y)
    return y / (1 - y * y)


def F(k, w):
    w = iv(w)
    return w * log(Fr(k + 1, k)) - log(k + 1) + w * log(w) - (w - 1) * log(w - 1)


def g(v):
    return iv(v) - 1 - log(v)


def D(s):
    return Fr(s)


y = D(".51")
# TeX name, value, sense, bound, where it is used
ROWS = [
    (r"F_2(\sqrt5-1)", F(2, W5), ">=", ".0053", "G2"),
    (r"F_2(1.5)", F(2, D("1.5")), ">=", ".46", "G3"),
    (r"F_2(2.53)", F(2, D("2.53")), ">=", "1.62", "G4"),
    (r"F_2(3.53)", F(2, D("3.53")), ">=", "2.43", "G5"),
    (r"F_3(1.53)", F(3, D("1.53")), ">=", ".0410", "H2, G4"),
    (r"F_3(2.4)", F(3, D("2.4")), ">=", ".93", "H3"),
    (r"F_3(2.53)", F(3, D("2.53")), ">=", "1.03", "G5"),
    (r"F_4(1.53)", F(4, D("1.53")), ">=", "-.281", "G5"),
    (r"g(1.2672)", g(D("1.2672")), "<=", ".031", "G3"),
    (r"g(4/3)", g(Fr(4, 3)), "<=", ".0457", "H3"),
    (r"g(5/3)", g(Fr(5, 3)), "<=", ".156", "G5"),
    (r"g(1.7663)", g(D("1.7663")), "<=", ".198", "G4"),
    (r"g(3)", g(3), "<=", ".902", "G5"),
    (r"\log(80000\cdot33.8)", log(80000 * D("33.8")), "<=", "14.82", "H2"),
    (r"\log 80800", log(80800), "<=", "11.31", "H3"),
    (r"\log 6640", log(6640), "<=", "8.81", "G4"),
    (r"2\log(7/6)", 2 * log(Fr(7, 6)), ">=", ".308", "H4"),
    (r"2+\log400", 2 + log(400), "<=", "8", "H4"),
    (r"a(.51)", a(y), "<=", ".6893", r"\eqref{sq}, \eqref{cube}"),
    (r"\delta(.51)\text{ for }k=3,\ N=600", iv(y * (1 + y * y)**2 / (3 * P * (1 - y * y)**4)), "<=", ".0015",
     r"\eqref{sq}, \eqref{cube}"),
    (r"(1-.6893)^2-.0015", iv((1 - D(".6893"))**2 - D(".0015")), ">=", ".09", r"\eqref{sq}"),
    (r"(1-.6893)^3-3\cdot.0015", iv((1 - D(".6893"))**3 - 3 * D(".0015")), ">=", ".02", r"\eqref{cube}"),
    (r"1.01(1+a(.8))^3", D("1.01") * (1 + a(D(".8")))**3, "<=", "33.8", "H2"),
    (r"1.01(1+a(.8434))^2", D("1.01") * (1 + a(D(".8434")))**2, "<=", "15.6", "G4"),
    (r"1-2a(.17)-.01", 1 - 2 * a(D(".17")) - D(".01"), ">=", ".63", "G2"),
    (r"\dfrac{a(.75)-1}{2(.75-(\sqrt5-1)/2)}", (a(D(".75")) - 1) / (2 * (D(".75") - W5 / 2)), "<=", "2.7065", "G2"),
    (r"(\frac12P+1)/(3P)", iv(Fr(P + 2, 6 * P)), "<=", ".17", "G2"),
    (r"\log\frac32+\log\frac{1.5P}{1.5P-N}", log(Fr(3, 2)) + log(Fr(3 * P, 3 * P - 2 * N)), ">=", "1.5", "G2"),
    (r"2.7065\,(1.5P+1)/P", iv(D("2.7065") * (D("1.5") * P + 1) / P), "<=", "4.07", "G2"),
    (r"4.07/(1.5\,e)", D("4.07") / (D("1.5") * E), "<=", "1", "G2"),
    (r"\log .63+.0053N", log(D(".63")) + D(".0053") * N, ">=", "2.7", "G2"),
    (r"(N+1.53P)/(2N)", iv((N + D("1.53") * P) / (2 * N)), "<=", "1.2672", "G3"),
    (r"(2N+1.53P)/(2N)", iv((2 * N + D("1.53") * P) / (2 * N)), "<=", "1.7663", "G4"),
    (r"2.53/3", iv(D("2.53") / 3), "<=", ".8434", "G4"),
]
L2E = log(2 * E)
# E(N) = alpha N - sum of beta log(c N + d) - gamma : TeX name, alpha, list of (beta, c, d), gamma, bound for E(600), bound for
# alpha - sum(beta)/600 (which is a lower bound for E'(N), N >= 600), where it is used
COMPARE = [
    (r".0410N-\log(1.53N+3.53)-14.82", D(".0410"), [(1, D("1.53"), D("3.53"))], iv(D("14.82")), "2.9", ".039", "H2, G4"),
    (r".93N-\log(2.4N+5)-\bigl(11.31+3\log(2e)+\tfrac32\log N+.1371N\bigr)", D(".93") - D(".1371"),
     [(1, D("2.4"), 5), (D("1.5"), 1, 0)], D("11.31") + 3 * L2E, "441", ".78", "H3"),
    (r"3(.308N-8-\log N)-1-\tfrac12\log(2N)", 3 * D(".308"), [(3, 1, 0), (D(".5"), 2, 0)], iv(25), "506", ".91", "H4"),
    (r".46N-\log(2.53N+3)+\log.08-\bigl(1+\tfrac12\log N+.031N\bigr)", D(".46") - D(".031"),
     [(1, D("2.53"), 3), (D(".5"), 1, 0)], 1 - log(D(".08")), "243", ".42", "G3"),
    (r"1.62N-\log(3.54N+3)-\bigl(\log(2e)+\tfrac12\log N+.198N\bigr)", D("1.62") - D(".198"),
     [(1, D("3.54"), 3), (D(".5"), 1, 0)], L2E, "840", "1.41", "G4"),
    (r"2.43N-\log(3.53N+4)-\bigl(\log(2e)+\tfrac12\log N+.902N\bigr)", D("2.43") - D(".902"),
     [(1, D("3.53"), 4), (D(".5"), 1, 0)], L2E, "904", "1.52", "G5"),
    (r".749N-2\log(2.6N)-\log160000-\log(1+4.04e^2N)-.312N", D(".749") - D(".312"),
     [(2, D("2.6"), 0), (1, D("4.04") * E * E, 1)], log(160000), "225", ".43", "G5"),
]


def good(value, sense, bound):
    return value.lo >= Fr(bound) if sense == ">=" else value.hi <= Fr(bound)


def compare(alpha, logs, gamma):
    assert all(beta >= 0 and iv(c).lo > 0 and d >= 0 for beta, c, d in logs)
    value = alpha * N - gamma
    for beta, c, d in logs:
        value = value - beta * log(c * N + iv(d))
    return value, iv(alpha - sum(Fr(beta) for beta, c, d in logs) / N)


def show(x):
    m = float((x.lo + x.hi) / 2)
    return f"{m:.6f}"


def tex():
    sign = {">=": r"\ge", "<=": r"\le"}
    out = [r"\newcommand{\constantrows}{%"]
    half = (len(ROWS) + 1) // 2
    for i in range(half):
        cells = []
        for r in (ROWS[i], ROWS[i + half]) if i + half < len(ROWS) else (ROWS[i],):
            cells.append(f"${r[0]}$&${sign[r[2]]}{r[3]}$&{r[4]}")
        out.append("&".join(cells) + (r"\\" if len(cells) == 2 else r"&&&\\"))
    out += ["}", r"\newcommand{\comparerows}{%"]
    for i, c in enumerate(COMPARE, 1):
        out.append(f"$E_{i}$&${c[0]}$&${c[4]}$&${c[5]}$&{c[6]}" + r"\\")
    return "\n".join(out + ["}"])


def main():
    if sys.argv[1:] == ["tex"]:
        print(tex())
        return
    bad = 0
    for name, value, sense, bound, where in ROWS:
        ok = good(value, sense, bound)
        bad += not ok
        print("ok " if ok else "BAD", name, "=", show(value), sense, bound)
    for i, (name, alpha, logs, gamma, at600, slope, where) in enumerate(COMPARE, 1):
        value, rate = compare(alpha, logs, gamma)
        ok = good(value, ">=", at600) and good(rate, ">=", slope) and Fr(at600) > 0 and Fr(slope) > 0
        bad += not ok
        print("ok " if ok else "BAD", f"E_{i}(600) =", show(value), ">=", at600, " rate", show(rate), ">=", slope)
    # planted errors: each bound moved by two units of its last digit against the inequality is refused where the bound is tight
    tight = 0
    for name, value, sense, bound, where in ROWS:
        step = Fr(1, 10**(len(bound.split(".")[1]) if "." in bound else 0))
        tight += not good(value, sense, Fr(bound) + (2 * step if sense == ">=" else -2 * step))
    print(f"planted errors: {tight} of {len(ROWS)} bounds are refused after a change by two units of the last digit")
    if tight < 25 or good(log(2), ">=", ".6931472") or good(log(2), "<=", ".6931471"):
        raise SystemExit("FAIL: planted errors not noticed")
    if bad:
        raise SystemExit(f"FAIL: {bad} constants are wrong")
    print(f"all {len(ROWS)} constants and {len(COMPARE)} comparisons are right")


main()
