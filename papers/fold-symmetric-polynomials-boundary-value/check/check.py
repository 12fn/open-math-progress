"""Checks the formulas of the paper with 60 digits, and Theorem 1(a) also exactly modulo prime numbers.
The coefficients are computed from the formula PRINTED in the source, with the recurrence for the Chebyshev polynomials
and their derivatives, not from the simplified form in the paper.
Every test is repeated with planted errors, which it has to notice. Standard library only."""
import os
import sys
from fractions import Fraction
from math import comb, factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hp import D, PI, cos, cosh, integral, integral_slow, sin, sinh

TINY = D(10) ** -40


class Wrong(Exception):
    pass


def need(condition, text):
    if not condition:
        raise Wrong(text)


def close(x, y, tol=TINY):
    return abs(x - y) <= tol * max(abs(x), abs(y))


# ---------------------------------------------------------------- the polynomial, as printed in the source
def printed(T, N, x, sine_ratio, one):
    """The coefficients of z^(T(j-1)+1), j = 1..N. x = cos(pi/(TN+2)), sine_ratio(p, q) = sin(p theta)/sin(q theta)."""
    U, V = [one, 2 * x], [0 * one, 2 * one]                         # U_n(x) and U'_n(x)
    for n in range(2, T * N + 1):
        U.append(2 * x * U[n - 1] - U[n - 2])
        V.append(2 * U[n - 1] + 2 * x * V[n - 1] - V[n - 2])
    result, product = [], one
    for j in range(1, N + 1):
        if j > 1:
            product = product * sine_ratio(2 + T * (j - 2), T * (j - 1))
        result.append(V[T * (N - j + 1)] / V[T * N] * product)
    return result


store = {}


def coefficients(T, N):
    if (T, N) not in store:
        theta = PI / (T * N + 2)
        store[T, N] = printed(T, N, cos(theta), lambda p, q: sin(p * theta) / sin(q * theta), D(1))
    return store[T, N]


def boundary(a):
    """F(e^(i pi/T)) e^(-i pi/T)"""
    return sum((-1) ** s * v for s, v in enumerate(a))


def product(T, N, bad=""):
    """Theorem 1(a)"""
    M, r = T * N + 2, D(1)
    if N % 2:
        for l in range(1, N + 1 if bad == "one factor too many" else N - 1, 2):
            r *= 4 * sin(PI * T * l / (2 * M)) ** 2
        return r
    for k in range(1, N // 2):
        r *= 4 * sin(PI * T * k / M) ** 2
    return r if bad == "no factor 2T/M" else r * 2 * T / M


def limit(T):
    return (-D(2).ln() * 2 / T).exp()


def sec2(T, N):
    return 1 / cos(PI / (T * N + 2)) ** 2


def eps(T, N):
    return (product(T, N) / limit(T) / sec2(T, N)).ln()


def koebe(T, s):
    """The coefficient c_s of z/(1-z^T)^(2/T)"""
    r = Fraction(1)
    for k in range(1, s + 1):
        r *= Fraction(2 + T * (k - 1), T * k)
    return D(r.numerator) / D(r.denominator)


# ---------------------------------------------------------------- the tests
def test_product(bad=""):
    count = 0
    for T in range(1, 9):
        for N in range(1, 31):
            need(close(boundary(coefficients(T, N)), product(T, N, bad)), f"T={T} N={N}")
            count += 1
    return f"{count} cases, T <= 8, N <= 30, 40 digits"


class Mod:
    """Numbers modulo a prime"""
    def __init__(self, v, p):
        self.v, self.p = v % p, p

    def _of(self, other):
        return other.v if isinstance(other, Mod) else other

    def __add__(self, o): return Mod(self.v + self._of(o), self.p)
    def __sub__(self, o): return Mod(self.v - self._of(o), self.p)
    def __mul__(self, o): return Mod(self.v * self._of(o), self.p)
    def __truediv__(self, o): return Mod(self.v * pow(self._of(o), -1, self.p), self.p)
    def __pow__(self, e): return Mod(pow(self.v, e, self.p), self.p)
    __radd__, __rmul__ = __add__, __mul__


def is_prime(n):
    """Miller and Rabin; with these bases it is a proof for n < 3 * 10^24."""
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    if any(n % b == 0 for b in bases):
        return n in bases
    d, r = n - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    for b in bases:
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def test_exact(bad=""):
    """e^(i theta) is replaced by an element z of order 2M in the field with p elements."""
    count = 0
    for T in range(1, 13):
        for N in range(1, 26):
            M = T * N + 2
            p = 10 ** 18 // (2 * M) * 2 * M + 1
            while not is_prime(p):
                p += 2 * M
            factors = [f for f in range(2, 2 * M + 1) if 2 * M % f == 0 and is_prime(f)]
            z = next(z for z in (pow(g, (p - 1) // (2 * M), p) for g in range(2, 200))
                     if all(pow(z, 2 * M // f, p) != 1 for f in factors))
            z = Mod(z, p)

            def sine(k):                                            # 2 i sin(k theta)
                return z ** k - z ** -k
            a = printed(T, N, (z + z ** -1) / 2, lambda k, l: sine(k) / sine(l), Mod(1, p))
            left = Mod(0, p)
            for s, v in enumerate(a):
                left = left + v * (-1) ** s
            right = Mod(1, p)                                       # 4 sin^2(t/2) = 2 - e^(it) - e^(-it)
            if N % 2:
                for l in range(1, N - 1, 2):
                    right = right * (Mod(2, p) - z ** (T * l) - z ** (-T * l))
            else:
                for k in range(1, N // 2):
                    right = right * (Mod(2, p) - z ** (2 * T * k) - z ** (-2 * T * k))
                right = right * (T if bad else 2 * T) / M
            need(left.v == right.v, f"T={T} N={N}")
            count += 1
    return f"{count} cases, T <= 12, N <= 25, each modulo one prime above 10^18"


def test_integral(bad=""):
    count = 0
    for T in range(1, 9):
        for N in (1, 2, 3, 4, 5, 8, 13, 30):
            w, b = D(T) / (T * N + 2), 1 - D(2) / T
            v = 1 - b * b

            def f(s):
                y = w * s
                return (b - sinh(b * y) / sinh(y)) / (s * sinh(s))
            e = integral(f, b * v * w * w / 6)
            if bad == "sign":
                e = -e
            if bad == "power":
                e += D(2).ln() / 10 ** 9
            need(close(boundary(coefficients(T, N)), limit(T) * sec2(T, N) * e.exp()), f"T={T} N={N}")
            count += 1
    return f"{count} cases, T <= 8, N up to 30, 40 digits"


def test_lemma(bad=""):
    for u in ("0.07", "0.3", "0.61", "0.9"):
        c = 1 - 2 * D(u)
        got = -integral(lambda s: (cosh(c * s) - 1) / (s * sinh(s)), c * c / 2, D("0.2"), D(1000))
        need(close(got, sin(PI * D(u)).ln()), "integral (9)")
    small = D(10) ** -12
    got = integral_slow(lambda s: (1 / s - 1 / sinh(s)) / s if small < s < 100 else D(1) / 6 if s <= small else 1 / s ** 2)
    need(close(got, D(2).ln() * (2 if bad else 1), D(10) ** -15), "integral (11)")
    return "the integrals (9), 40 digits, and (11), 15 digits"


def test_bounds(bad=""):
    count = 0
    for T in range(1, 9):
        last = None
        for N in list(range(1, 61)) + [301, 1000]:
            M, e, S = D(T * N + 2), eps(T, N), product(T, N)
            up = PI ** 2 * (T - 1) * (T - 2) / (6 * T * M ** 2)
            low = up - PI ** 4 * T * (T - 1) * (T - 2) / ((800 if bad == "lower" else 80) * M ** 4)
            if bad == "upper":
                up *= D("0.999")
            if T <= 2:
                need(abs(e) < TINY, "eps is not 0")
            else:
                need(0 < e and low < e < up, f"T={T} N={N}")
            need(S > limit(T) and (last is None or S < last), f"not decreasing, T={T} N={N}")
            last = S
            count += 1
    return f"{count} cases, T <= 8, all N <= 60 and N = 301, 1000; decreasing, above the limit"


def bernoulli(n):
    b = [Fraction(1)]
    for m in range(1, n + 1):
        b.append(-sum(comb(m + 1, k) * b[k] for k in range(m)) / (m + 1))
    return b


def test_series(bad=""):
    """The error after k terms, divided by the next term, is close to 1."""
    b, worst = bernoulli(12), D(0)
    for T in range(3, 9):
        N = 3000 // T
        w, e = D(T) / (T * N + 2), eps(T, N)
        for m in range(1, 5):
            x = Fraction(1, T)
            poly = sum(comb(2 * m + 1, k) * b[k] * x ** (2 * m + 1 - k) for k in range(2 * m + 2))
            c = Fraction(2 ** (2 * m + 1) * (2 ** (2 * m) - 1)) * abs(b[2 * m]) * poly / (2 * m * factorial(2 * m + 1))
            term = D(c.numerator) / D(c.denominator) * PI ** (2 * m) * w ** (2 * m)
            if m == 1:
                need(close(term, PI ** 2 * (T - 1) * (T - 2) / (6 * T * D(T * N + 2) ** 2)), "first term")
            if bad and m == 3:
                term *= D("1.01")
            worst = max(worst, abs(e / term - 1))
            e -= term
        need(worst < D("0.001"), f"T={T}")
    return f"4 terms, 3 <= T <= 8, M about 3000; largest relative error {worst:.1e}"


def test_next_term(bad=""):
    worst = D(0)
    for T in range(1, 9):
        x = [abs((T * N + 2) ** 4 * (product(T, N) / limit(T) - 1 - PI ** 2 * (T + 1) * (T + (1 if bad else 2)) / (6 * T * D(T * N + 2) ** 2)))
             for N in (300, 600, 1200)]
        need(abs(x[1] / x[0] - 1) < D("0.01") and abs(x[2] / x[1] - 1) < D("0.01"), f"T={T}")
        worst = max(worst, x[2])
    return f"T <= 8, N = 300, 600, 1200; error times M^4 is stable and at most {worst:.0f}"


def factors(T, N):
    """P_s and L_s from the formulas (4) and (5)"""
    M, th = T * N + 2, PI / (T * N + 2)
    si = [sin(k * T * th) for k in range(N + 1)]
    P, L = [D(1)], []
    for s in range(1, N + 1):
        P.append(P[-1] * si[N - s + 1] / si[s])
    for s in range(N):
        n = T * s + 1
        L.append((1 - D(n) / M) * cos(n * th) / cos(th) + sin(n * th) / (M * sin(th)))
    return P, L


def test_coefficients(bad=""):
    worst, count = D(0), 0
    for T in range(1, 9):
        for N in (1, 2, 3, 4, 7, 10, 25, 60):
            M, th = D(T * N + 2), PI / (T * N + 2)
            a, (P, L) = coefficients(T, N), factors(T, N)
            need(close(P[N], D(1)), "P_N")
            need(all(L[s + 1] < L[s] for s in range(N - 1)) and close(L[0], D(1)) and L[-1] > 0, "L_s")
            for s in range(N):
                need(close(a[s], P[s] * L[s]) and close(P[s], P[N - s]), f"T={T} N={N} s={s}")
                count += 1
                if 2 * s > N:
                    continue
                n = T * s + 1
                x = (2 / D(T) - 1) * (sin(n * th) / (n * sin(th))).ln()
                delta = x - (P[s] / koebe(T, s)).ln()
                if T <= 2 or s == 0:
                    need(abs(delta) < TINY, f"delta is not 0, T={T} N={N} s={s}")
                else:
                    bound = D(2) / 3 * (T - 2) * T * T * s * (T * s + T + 2) / M ** 4
                    if bad:
                        bound /= 2
                    need(0 <= delta <= bound, f"delta, T={T} N={N} s={s}")
                    worst = max(worst, delta / bound)
    return f"{count} coefficients, T <= 8, N <= 60, 40 digits; delta at most {worst:.2f} of its bound"


def test_fixed(bad=""):
    worst = D(0)
    for T in range(1, 7):
        for s in range(1, 6):
            x = []
            for N in (400, 800):
                M = D(T * N + 2)
                P, L = factors_one(T, N, s)
                guess = 1 - PI ** 2 * (T + 1) * s * (T * s + 2) / (3 * M ** 2)
                guess += (-1 if bad else 1) * PI ** 2 * T * s * (T * s + 1) * (T * s + 2) / (3 * M ** 3)
                x.append(M ** 4 * (P * L / koebe(T, s) - guess))
            need(abs(x[1] / x[0] - 1) < D("0.02"), f"T={T} s={s}")
            worst = max(worst, abs(x[1]) / (T * s + 2) ** 4)
    return f"T <= 6, s <= 5, N = 400, 800; error times M^4 is stable, at most {worst:.1f} (Ts+2)^4"


def factors_one(T, N, s):
    M, th = T * N + 2, PI / (T * N + 2)
    P, n = D(1), T * s + 1
    for k in range(1, s + 1):
        P *= sin((N - k + 1) * T * th) / sin(k * T * th)
    return P, (1 - D(n) / M) * cos(n * th) / cos(th) + sin(n * th) / (M * sin(th))


# 1/Gamma(x) from Gamma(x+n) = x(x+1)...(x+n-1) Gamma(x) and Stirling's series for Gamma(x+n)
def inverse_gamma(x):
    n = 40
    y, r = x + n, D(1)
    for k in range(n):
        r *= x + k
    b, series = bernoulli(24), D(0)
    for m in range(1, 13):
        c = b[2 * m] / (2 * m * (2 * m - 1))
        series += D(c.numerator) / D(c.denominator) / y ** (2 * m - 1)
    return r * (-((y - D("0.5")) * y.ln() - y + (2 * PI).ln() / 2 + series)).exp()


def test_bulk(bad=""):
    need(close(inverse_gamma(D(1)), D(1), D(10) ** -30) and close(inverse_gamma(D(1) / 2) ** 2, 1 / PI, D(10) ** -30), "gamma")
    worst = D(0)
    for T in range(1, 7):
        g = inverse_gamma(D(2) / T)
        x = []
        for N in (50, 100, 200):
            P, L = factors(T, N)
            M, m = D(T * N + 2), D(0)
            for s in range(1, N):
                t = (T * s + 1) / M
                shape = (M * sin(PI * t) / (PI * T)) ** (2 / D(T) - 1)
                shape *= (1 - t) * cos(PI * t) + (sin(PI * t) / PI if not bad else sin(PI * t) / 3)
                m = max(m, min(s, N - s) * abs(P[s] * L[s] / (g * shape) - 1))
            x.append(m)
        need(max(x) < 5 and x[2] < x[0] * D("1.2"), f"T={T}")
        worst = max(worst, max(x))
    return f"T <= 6, N = 50, 100, 200, all s; relative error times min(s,N-s) at most {worst:.2f}"


def test_end(bad=""):
    for T in range(1, 7):
        for m in range(1, 5):
            x = []
            for N in (400, 800):
                M = D(T * N + 2)
                P, L = factors_one(T, N, m)[0], factors_one(T, N, N - m)[1]
                guess = koebe(T, m) * PI ** 2 * T * m * (T * m + 1) * (T * m + (1 if bad else 2)) / (3 * M ** 3)
                x.append(M ** 2 * (P * L / guess - 1))
            need(abs(x[1] - x[0]) < D("0.02") * abs(x[0]) + D("0.05"), f"T={T} m={m}")
    return "T <= 6, N - s <= 4, N = 400, 800; relative error times M^2 is stable"


def test_known(bad=""):
    for T in range(1, 31):
        need(close(product(T, 3), 4 * cos(PI * (1 + T) / (2 + 3 * T)) ** 2), "trinomials")
        need(close(product(T, 2), D(T) / (T + (2 if bad else 1))), "binomials")
    for N in range(1, 31):
        need(close(product(1, N), sec2(1, N) / 4) and close(product(2, N), sec2(2, N) / 2), "T = 1, 2")
        for T in range(1, 13):
            low = limit(T) / cos(PI / (T * (N - 1) + 3)) ** (D(2) / T)
            need(low <= product(T, N) * (1 + TINY), "lower bound of Section 6")
    return "N = 2, N = 3, T = 1, T = 2 agree; the lower bound of Section 6 is below the value for T <= 12, N <= 30"


def test_example(bad=""):
    a = coefficients(3, 3)
    need([f"{v:.5f}" for v in a] == ["1.00000", "0.40707", "0.09735" if not bad else "0.09753"], "coefficients")
    need(f"{boundary(a):.5f}" == "0.69028" and f"{product(3, 3):.5f}" == "0.69028" and f"{limit(3):.4f}" == "0.6300", "values")
    least = min((1 + a[1] * cos(3 * t) + a[2] * cos(6 * t)) ** 2 + (a[1] * sin(3 * t) + a[2] * sin(6 * t)) ** 2
                for t in (PI * k / 600 for k in range(201)))
    need(close(least, boundary(a) ** 2), "nearest point")
    return "T = 3, N = 3: 1 - 0.40707 + 0.09735 = 0.69028, limit 0.6300; no point of the curve is nearer to 0"


def test_table(bad=""):
    name = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "paper", "paper.tex")
    text = open(name, encoding="utf-8").read().split("% table of values\n")[1].split("% end of table")[0]
    want = ""
    for T in range(1, 7):
        row = [f"{product(T, N):.6f}" for N in (3, 10, 100, 1000)] + [f"{limit(T):.6f}"]
        row.append(f"{PI ** 2 * (T + 1) * (T + 2) / (6 * T):.4f}")
        want += f"${T}$ & " + " & ".join(row) + r" \\" + "\n"
    need(text == (want.replace("0.6", "0.7") if bad else want), "table in paper.tex, expected:\n" + want)
    return "the table in the paper"


TESTS = [
    ("Theorem 1(a), closed product", test_product, ["no factor 2T/M", "one factor too many"]),
    ("Theorem 1(a), exact", test_exact, ["factor T/M"]),
    ("Theorem 1(b), integral formula", test_integral, ["sign", "power"]),
    ("Lemma 4", test_lemma, ["factor 2"]),
    ("Theorem 1(c) and (d), bounds", test_bounds, ["upper", "lower"]),
    ("Theorem 1(d), next term", test_next_term, ["T+1 for T+2"]),
    ("Theorem 1(e), series", test_series, ["third term"]),
    ("Theorem 2(a), coefficients", test_coefficients, ["half of the bound"]),
    ("Theorem 2(b), fixed index", test_fixed, ["sign"]),
    ("Theorem 2(c), middle", test_bulk, ["3 for pi"]),
    ("Theorem 2(d), right end", test_end, ["Tm+1 for Tm+2"]),
    ("Known cases", test_known, ["T+2 for T+1"]),
    ("Example", test_example, ["two digits exchanged"]),
    ("Table", test_table, ["digit"]),
]

if __name__ == "__main__":
    failed = False
    for name, test, planted in TESTS:
        try:
            print(f"{name}: {test()}", flush=True)
        except Wrong as error:
            print(f"{name}: WRONG, {error}", flush=True)
            failed = True
        for bad in planted:
            try:
                test(bad)
                print(f"   planted error NOT NOTICED: {bad}", flush=True)
                failed = True
            except Wrong:
                print(f"   planted error noticed: {bad}", flush=True)
    print("A TEST FAILED" if failed else "ALL TESTS PASS")
    sys.exit(1 if failed else 0)
