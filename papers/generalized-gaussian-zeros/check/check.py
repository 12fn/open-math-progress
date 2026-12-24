"""Tests for the paper, with 280 digits. Every test is repeated with planted errors, which it has to notice.
Tests, not proofs. Only the statements marked "certified" rest on error bounds (and on the correctness of this program).
Standard library only."""
import cmath
import math
import os
import re
import sys
from decimal import localcontext

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hp import D, PI, Fraction, coefficient, cos, dec, factorial, gamma, moment, phi, phi_complex, sign, sin, zero

H = Fraction(1, 2)
NOT_EVEN = [5 * H, Fraction(3), 7 * H, 9 * H, Fraction(5)]
PAPER = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "paper", "paper.tex")


class Wrong(Exception):
    pass


def need(condition, text):
    if not condition:
        raise Wrong(text)


def power(x, y):
    x, y = (dec(z) if isinstance(z, (int, Fraction)) else z for z in (x, y))
    return x ** y


def c(p):
    """The constant c_p of the density"""
    return 1 / (2 * power(2, 1 / Fraction(p)) * gamma(1 + 1 / Fraction(p)))


# ---------------------------------------------------------------- the series against the integral
def test_series(bad=""):
    """x = exp(u - exp(-u)), trapezoidal rule in u"""
    def integral(p, t):
        step, total = D(1) / 80, D(0)
        for n in range(-400, 1000):
            u = n * step
            x = (u - (-u).exp()).exp()
            w = power(x, p) / 2
            if w > 150:
                break
            total += (-w).exp() * cos(t * x) * x * (1 + (-u).exp())
        return total * step
    for p in (5 * H, Fraction(3), Fraction(4), Fraction(6)):
        used = p + Fraction(1, 10 ** 9) if bad else p
        for t in (D(2), D(7)):
            need(abs(2 * c(p) * integral(used, t) - phi(p, t)[0]) < D(10) ** -30, f"p={p} t={t}")
    return "8 values, 30 digits"


# ---------------------------------------------------------------- Lemma 4, the function F of Laguerre's theorem
def test_F(bad=""):
    for m in range(2, 7):
        A = 1 / D(4 * m if not bad else 2 * m)
        C = PI.sqrt() * (2 * PI) ** (D(m - 1) / 2)
        for k in range(9):
            left = gamma(Fraction(2 * k + 1, 2 * m)) * factorial(k) / factorial(2 * k)
            right = C * A ** k
            for j in range(1, m):
                right /= gamma(Fraction(2 * k + 1 + 2 * j, 2 * m))
            need(abs(left / right - 1) < D(10) ** -250, f"m={m} k={k}")
            a = left * power(2, Fraction(k, m)) / gamma(Fraction(1, 2 * m)) / factorial(k)
            need(abs(a / coefficient(2 * m, k) - 1) < D(10) ** -250, f"coefficient, m={m} k={k}")
    return "p = 4, 6, ..., 12, k <= 8, 250 digits"


# ---------------------------------------------------------------- p not an even integer: the tail with its error bound
def tail(p, t):
    return c(p) * gamma(p + 1) * sin(PI * dec(p) / 2) * power(t, -p - 1)


def tail_error(p, t):
    return 2 * c(p) * gamma(2 * p + 1) / 8 * power(t * sin(PI / (2 * dec(p))), -2 * p - 1)


def test_tail(bad=""):
    for p in NOT_EVEN + [Fraction(29, 7)]:
        for t in (D(5), D(12), D(25), D(50)):
            v, e = phi(p, t)
            main = tail(p + (Fraction(1, 20) if bad == "exponent" else 0), t)
            if bad == "sign":
                main = -main
            need(abs(v - main) <= tail_error(p, t) + e, f"p={p} t={t}")
    return "p = 5/2, 3, 7/2, 29/7, 9/2, 5, t = 5, 12, 25, 50"


def last_possible(p):
    """No real zero beyond this number, because there the main term of the tail is larger than the error bound."""
    s = abs(sin(PI * dec(p) / 2)) * sin(PI / (2 * dec(p))) ** dec(2 * p + 1)
    return power(gamma(2 * p + 1) / (4 * gamma(p + 1) * s), 1 / p)


ORDER = 12


def positive_zeros(p):
    """Certified number of zeros in (0, oo). Taylor's formula at t with the remainder bounded by E|X|^ORDER: either there is
    no zero in [t, t + h], or phi_p is strictly monotone there and the signs at both ends decide."""
    end, t, count, last = last_possible(p), D(0), 0, None
    M = moment(p, ORDER)
    f = [D(factorial(j)) for j in range(ORDER + 1)]
    while t < end:
        values = [phi(p, t, j) for j in range(ORDER)]

        def nonzero(i, h):
            v, e = values[i]
            rest = sum((abs(values[j][0]) + values[j][1]) * h ** (j - i) / f[j - i] for j in range(i + 1, ORDER))
            return abs(v) - e > rest + M * h ** (ORDER - i) / f[ORDER - i]
        h, h1 = D(2), D(2)
        while not nonzero(0, h):
            h /= 2
            if h < D(10) ** -9:
                h = D(0)
                break
        while not nonzero(1, h1):
            h1 /= 2
            if h1 < D(10) ** -9:
                h1 = D(0)
                break
        need(h or h1, "no step possible")
        if h < h1 and sign(p, t) != sign(p, t + h1):
            count, last = count + 1, zero(p, t, t + h1)
        t += max(h, h1)
    return count, last, end


def test_counts(bad=""):
    rows = []
    for p in NOT_EVEN:
        n, last, end = found.setdefault(("count", p), None) or positive_zeros(p)
        found["count", p] = n, last, end
        need(n >= p // 2, f"p={p}: fewer than [p/2] zeros")
        need((-1) ** n == sign(p, end), f"p={p}: parity")
        rows.append((p, n, last, end))
    compare("counts", [[p, n, f"{last:.4f}", f"{end:.1f}"] for p, n, last, end in rows], bad)
    return "; ".join(f"p={p}: {n}, last {last:.4f}" for p, n, last, end in rows)


# ---------------------------------------------------------------- p even: zeros and phase
found = {}


def constants(p):
    """lambda, rho, b, delta, d of the paper"""
    theta = PI / (2 * (p - 1))
    rho = Fraction(p, p - 1)
    K = Fraction((p - 2) * (2 * p - 1), 24 * (p - 1))
    return power(Fraction(2, p), Fraction(1, p)), rho, cos(theta) / dec(rho), (p - 2) * theta / 2, dec(K) * cos(theta)


def guess(p, k):
    """The solution of b s - delta - d/s = pi/2 + pi k as a value of t"""
    lam, rho, b, delta, d = constants(p)
    y = PI / 2 + PI * k + delta
    return power((y + (y * y + 4 * b * d).sqrt()) / (2 * b), 1 / rho) / lam


def zeros(p, n):
    """The zeros number 0, ..., n - 1 near the values predicted by the phase"""
    z = found.setdefault(p, [])
    while len(z) < n:
        k = len(z)
        g, up = guess(p, k), guess(p, k + 1)
        z.append(zero(p, g - (up - g) / 3, g + (up - g) / 3))
    return z[:n]


def test_phase(bad=""):
    text = []
    for p in (4, 6, 8, 10):
        lam, rho, b, delta, d = constants(p)
        if bad == "d":
            d = -d
        if bad == "delta":
            delta += D("0.001")
        if bad == "K":
            d = d * (2 * p - 1) / (2 * p + 1)
        rest = []
        for k, t in enumerate(zeros(p, 40)):
            s = power(lam * t, rho)
            rest.append(s * s * (b * s - delta - d / s - PI / 2 - PI * k))
        need(all(abs(r) < D("1.5") for r in rest[9:]), f"p={p}: {rest[9]:.4f} {rest[-1]:.4f}")
        text.append(f"p={p}: {rest[9]:.3f}, {rest[-1]:.3f}")
    return "s^2 * rest at k = 9, 39: " + "; ".join(text)


def test_gaps(bad=""):
    for p in (4, 6, 8, 10):
        z = zeros(p, 40)
        gaps = [y - x for x, y in zip(z, z[1:])]
        if bad:
            gaps.insert(20, gaps[21])
        need(all(x > y for x, y in zip(gaps, gaps[1:])), f"p={p}")
    return "p = 4, 6, 8, 10: decreasing up to number 40"


def inside(p, R, N=600):
    """The number of complex zeros with |t| < R: winding of phi_p(sqrt(w)) on the circle |w| = R^2, twice."""
    R2, last, total = R * R, None, 0.0
    K = 0
    while K < 10 or coefficient(p, K) * R2 ** K > D(10) ** -40:
        K += 1
    for n in range(N + 1):
        x, y = R2 * cos(2 * PI * n / N), R2 * sin(2 * PI * n / N)
        u, v = D(0), D(0)
        for k in range(K, -1, -1):
            u, v = u * x - v * y + (-1) ** k * coefficient(p, k), u * y + v * x
        size = (u * u + v * v).sqrt()
        q = complex(float(u / size), float(v / size))
        if last is not None:
            step = cmath.phase(q / last)
            need(abs(step) < 1, "circle too coarse")
            total += step
        last = q
    return 2 * round(total / (2 * math.pi))


def test_complex(bad=""):
    text = []
    for p, m, N in ((4, 40, 1500), (6, 40, 1500), (8, 12, 600)):
        z = zeros(p, m + 1)
        n = inside(p, (z[m - 1] + z[m]) / 2, N)
        need(n == (2 * m if not bad else 2 * m + 2), f"p={p}: {n} zeros")
        text.append(f"p={p}: {n} complex, {2 * m} real")
    for p in (Fraction(3), Fraction(5)):
        real = 2 * found["count", p][0]
        n = inside(p, D(30))
        need(n > real, f"p={p}: {n} zeros")
        text.append(f"p={p}: {n} complex, {real} real")
    return "; ".join(text)


def test_line(bad=""):
    """Lemma 5: on the line Im u = sin(theta) the maximum of Re h is at u_0 and at its mirror image only."""
    for p in range(4, 42, 2):
        theta = math.pi / (2 * (p - 1))
        height, top = math.sin(theta * (1.3 if bad else 1)), -math.sin(theta) * (p - 1) / p
        for n in range(4001):
            u = complex(n / 2000, height)
            value = (1j * u - u ** p / p).real
            distance = abs(u - cmath.exp(1j * theta))
            need(value <= top - math.sin(theta) / p * min(0.5, p * (p - 1) / 8 * distance ** 2) + 1e-13, f"p={p} v={u.real}")
    return "p = 4, 6, ..., 40, floating point"


# ---------------------------------------------------------------- Theorem 1, both even
def test_scale(bad=""):
    """p = q = 4, L = alpha^(4/3) = 4, 7, 10: the leading terms allow L s_k to be a zero. The second term does not.
    The distance from L s_k to the next zero, times b s_k, tends to d (L - 1/L)."""
    text = []
    lam, rho, b, delta, d = constants(4)
    if bad:
        d = -d
    z = zeros(4, 80)
    s = [power(lam * t, rho) for t in z]
    for L in (4, 7, 10):
        defect = []
        for k in range(8):
            n = L * k + 2 * (L - 1) // 3
            alpha = power(L, 1 / rho)
            v, e = phi(4, alpha * z[k])
            need(abs(v) > e, "not certified")
            defect.append(b * s[k] * (L * s[k] - s[n]))
        limit = d * (L - 1 / D(L))
        need(abs(defect[-1] / limit - 1) < D("0.06") and abs(defect[-1] - limit) < abs(defect[1] - limit), f"L={L}")
        text.append(f"L={L}: {defect[1]:.4f}, {defect[-1]:.4f}, limit {limit:.4f}")
    return "at k = 1, 7: " + "; ".join(text)


def test_alphas(bad=""):
    """Certified: for each alpha of a list there is a zero t of phi_p with phi_q(alpha t) not zero."""
    count = 0
    for q, p in ((4, 4), (6, 6), (4, 6), (4, 8), (6, 8)):
        for n in range(1, 101):
            alpha = D(n) / 10
            if q == p and n == 10:
                if not bad:
                    continue
            need(any(abs(v) > 10 ** 3 * (e + D(10) ** -45) for v, e in (phi(q, alpha * t) for t in zeros(p, 3))),
                 f"q={q} p={p} alpha={alpha}")
            count += 1
    return f"{count} triples (q, p, alpha), alpha = 0.1, 0.2, ..., 10"


# ---------------------------------------------------------------- the rays
def test_ray(bad=""):
    """On the ray arg z = pi/(2p) the modulus of phi_p is c_p |x_0| (4 pi/(p (p-1) R))^(1/2) (1 + small), R = |x_0|^p."""
    text = []
    for p in (Fraction(5, 4), 3 * H, Fraction(9, 5), Fraction(3)):
        angle = PI / (2 * dec(p)) * (1 if not bad else D("0.97"))
        ratio = []
        for R in (D(40), D(160)):
            x0 = power(R, 1 / p)
            r = dec(p) / 2 * power(x0, p - 1)
            u, v = phi_complex(p, r * cos(angle), r * sin(angle))
            ratio.append((u * u + v * v).sqrt() / (c(p) * x0 * (4 * PI / (dec(p * (p - 1)) * R)).sqrt()))
        need(abs(ratio[1] - 1) < D("0.06"), f"p={p}: {ratio[0]:.4f}, {ratio[1]:.4f}")
        text.append(f"p={p}: {ratio[0]:.4f}, {ratio[1]:.4f}")
    return "quotient at R = 40, 160: " + "; ".join(text)


def test_ray_zeros(bad=""):
    """p = 3/2, rho = 3: the zeros in the open first quadrant with |z| < 5. Newton; the next zero is guessed from the last two,
    because z^3 grows by nearly equal steps. The winding number shows that none is missing.
    The arguments increase, below pi/(2p) = 60 degrees. So here no two zeros are on one ray from 0."""
    p = 3 * H

    def f(z):
        with localcontext() as context:
            context.prec = 100
            u, v = phi_complex(p, D(z.real), D(z.imag), 500)
            return complex(float(u), float(v))

    def newton(z):
        for _ in range(40):
            step = f(z) * 2e-6 / (f(z + 1e-6) - f(z - 1e-6))
            z -= step
            if abs(step) < 1e-9:
                return z
        raise Wrong("Newton does not converge")
    zs = [newton(1.5 + 1.66j), newton(1.68 + 2.2j)]
    while True:
        z = newton((2 * zs[-1] ** 3 - zs[-2] ** 3) ** (1 / 3))
        if abs(z) >= 5:
            break
        zs.append(z)
    n = inside(p, D(5), 2000)
    need(4 * len(zs) == n, f"{len(zs)} zeros found, {n} in the disc: {zs}")
    degrees = [math.degrees(cmath.phase(z)) for z in zs]
    if bad:
        degrees[2] = degrees[1]
    need(all(x < y < 60 for x, y in zip(degrees, degrees[1:])), "arguments")
    return f"{len(zs)} zeros, the first {zs[0]:.4f}, degrees " + ", ".join(f"{x:.2f}" for x in degrees)


# ---------------------------------------------------------------- the tables of the paper
def compare(name, rows, bad=""):
    if not os.path.isfile(PAPER):
        raise Wrong("paper.tex is missing")
    text = open(PAPER, encoding="utf-8").read()
    part = re.search(rf"% table {name}\n(.*?)% end of table", text, re.S)
    need(part, f"table {name} not found")
    printed = [re.findall(r"-?\d+(?:/\d+)?(?:\.\d+)?", line) for line in part.group(1).strip().split("\n")]
    computed = [[str(x) for x in row] for row in rows]
    if bad:
        computed[-1][-1] = computed[-1][-1][:-1] + str((int(computed[-1][-1][-1]) + 1) % 10)
    need(printed == computed, f"table {name}: computed {computed}, printed {printed}")


def test_table(bad=""):
    rows = []
    for k in (0, 1, 2, 3, 4, 9, 19, 39):
        row = [k + 1]
        for p in (4, 6):
            z = zeros(p, k + 2)
            row += [f"{z[k]:.6f}", f"{guess(p, k):.6f}", f"{z[k + 1] - z[k]:.4f}"]
        rows.append(row)
    compare("zeros", rows, bad)
    return "zeros for p = 4 and 6 as printed"


TESTS = [("series against integral", test_series, ["p"]), ("Lemma 4: product for F", test_F, ["A"]),
         ("Lemma 1: tail with error bound", test_tail, ["sign", "exponent"]),
         ("number of positive zeros, certified", test_counts, ["table"]),
         ("Lemma 5: phase for even p", test_phase, ["d", "delta", "K"]), ("gaps between zeros", test_gaps, ["order"]),
         ("zeros in a disc", test_complex, ["number"]), ("Lemma 5: maximum on the line", test_line, ["height"]),
         ("Theorem 1, step 9: q = p = 4, integer L", test_scale, ["d"]), ("Theorem 1, zeros do not match, certified", test_alphas, ["alpha = 1"]),
         ("Lemma 2: the critical ray", test_ray, ["angle"]), ("zeros for p = 3/2", test_ray_zeros, ["equal arguments"]),
         ("table of zeros", test_table, ["digit"])]

if __name__ == "__main__":
    good = True
    for name, test, errors in TESTS:
        try:
            print(f"{name}: OK ({test()})", flush=True)
        except (Wrong, ArithmeticError) as reason:
            good = False
            print(f"{name}: WRONG ({reason})", flush=True)
        for bad in errors:
            try:
                test(bad)
                good = False
                print(f"  planted error in {bad}: NOT NOTICED", flush=True)
            except Wrong:
                print(f"  planted error in {bad}: noticed", flush=True)
    print("ALL TESTS PASS" if good else "SOME TESTS FAILED")
    sys.exit(0 if good else 1)
