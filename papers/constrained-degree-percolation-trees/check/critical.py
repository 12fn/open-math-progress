"""Critical times of constrained-degree percolation on T_d, with error bounds. Standard library only.

In the scaled time x = d t the critical time is the only zero in (0, 1.28] of R, where (Corollary 7 of the paper)
    y' = a,  a' = -y^(k-1) w a,  h' = -(k-1) y^(k-2) w a,  w' = -(d-k) w r a,  r' = r^2 a,  P' = R + h P,  R' = -h P'
with y = P = 0, a = h = R = 1, w = C(d-1,k-1)/d^(k-1), r = 1/d at x = 0. Here y = d G(x/d), a = P(Bin(d,y/d) <= k-1),
h = P(Bin(d-1,y/d) <= k-2), r = 1/(d-y). For d = infinity: w' = -w a and w = 1/(k-1)! at x = 0. In addition F' = a^2.

An interval is a pair of integers, in units of 2^-BITS, rounded outwards. One step: find a box that the solution cannot leave,
then use the Taylor polynomial, with the last coefficient taken over the box."""
import sys
from fractions import Fraction
from math import comb, factorial

BITS, ORDER, STEP = 130, 18, 16      # step size 1/STEP
ONE = 1 << BITS


def rat(p, q=1):
    return (p * ONE // q, -(-p * ONE // q))


def add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def mul(u, v):
    c = (u[0] * v[0], u[0] * v[1], u[1] * v[0], u[1] * v[1])
    return (min(c) >> BITS, -(-max(c) >> BITS))


def over(u, n):
    return (u[0] // n, -(-u[1] // n))


def times(u, n):
    return (u[0] * n, u[1] * n) if n >= 0 else (u[1] * n, u[0] * n)


def taylor(state, d, k, order):
    "Taylor coefficients 0..order of the solution that starts at state"
    y, a, h, w, r, P, R, F = s = [[v] for v in state]
    products = {}

    def coeff(name, f, g, n):
        z = (0, 0)
        for i in range(n + 1):
            z = add(z, mul(f[i], g[n - i]))
        products.setdefault(name, []).append(z)
        return products[name]

    for n in range(order):
        wa = coeff("wa", w, a, n)
        q, top = wa, None
        for j in range(1, k):                    # q = y^j w a
            q = coeff(j, y, q, n)
            if j == k - 2:
                top = q
        hP = coeff("hP", h, P, n)
        dP = products.setdefault("dP", [])
        dP.append(add(R[n], hP[n]))
        if d:
            ra = coeff("ra", r, a, n)
            dw, dr = times(coeff("wra", w, ra, n)[n], k - d), coeff("rra", r, ra, n)[n]
        else:
            dw, dr = times(wa[n], -1), (0, 0)
        slope = (a[n], times(q[n], -1), times(top[n], 1 - k), dw, dr, dP[n], times(coeff("hdP", h, dP, n)[n], -1), coeff("aa", a, a, n)[n])
        for f, v in zip(s, slope):
            f.append(over(v, n + 1))
    return s


def advance(state, d, k, size):
    "the solution after the time size, a fraction 0 < size <= 1/STEP"
    H = rat(size.numerator, size.denominator)
    pad = [ONE // 8] * 8
    pad[3], pad[4] = state[3][1] // 8 + 1, state[4][1] // 8     # w and r can be very small
    box = [(u - p, v + p) for (u, v), p in zip(state, pad)]
    for s, b, c in zip(state, box, taylor(box, d, k, 1)):
        m = mul((0, H[1]), c[1])
        assert b[0] <= s[0] + m[0] and s[1] + m[1] <= b[1], "box too small"
    near, far = taylor(state, d, k, ORDER - 1), taylor(box, d, k, ORDER)
    out = []
    for p, q in zip(near, far):
        z = q[ORDER]
        for c in reversed(p):
            z = add(mul(z, H), c)
        out.append(z)
    return out


def critical(d, k, halvings=70):
    "(lo, hi, F at lo, F at hi) with lo < d t_c < hi; d = 0 stands for infinity. In units of 2^-BITS"
    zero, one = (0, 0), rat(1)
    w = rat(comb(d - 1, k - 1), d ** (k - 1)) if d else rat(1, factorial(k - 1))
    state, x, size = [zero, one, one, w, rat(1, d) if d else zero, zero, one, zero], Fraction(0), Fraction(1, STEP)
    while True:
        new = advance(state, d, k, size)
        if new[6][1] < 0:
            break
        assert new[6][0] > 0
        state, x = new, x + size
        assert x <= Fraction(5, 4)
    lo, hi = Fraction(0), size
    low, high = state, new
    for _ in range(halvings):
        mid = (lo + hi) / 2
        s = advance(state, d, k, mid)
        if s[6][0] > 0:
            lo, low = mid, s
        elif s[6][1] < 0:
            hi, high = mid, s
        else:
            break                               # the sign is not certain any more
    a, b = x + lo, x + hi
    return a.numerator * ONE // a.denominator, -(-b.numerator * ONE // b.denominator), low[7][0], high[7][1]


def show(lo, hi, digits=15):
    "common decimal digits, rounded down; the true value is between this number and the next one"
    s = str(lo * 10**digits >> BITS)
    assert str(hi * 10**digits >> BITS) == s
    s = s.zfill(digits + 1)
    return s[:-digits] + "." + s[-digits:]


def eigenvalue(d, k, x, n=1500):
    "a different method, in floating point: largest eigenvalue of the kernel by the midpoint rule and power iteration"
    law = lambda m, j, p: sum(comb(m, i) * p**i * (1 - p) ** (m - i) for i in range(j + 1))
    s, y, H = x / n, 0.0, []
    for _ in range(n):
        half = y + s / 2 * law(d, k - 1, y / d)
        H.append(law(d - 1, k - 2, half / d))
        y += s * law(d, k - 1, half / d)
    f = [1.0] * n
    for _ in range(40):
        tail, back = 0.0, [0.0] * n
        for i in range(n - 1, -1, -1):
            back[i] = tail
            tail += H[i] * f[i]
        head, g = 0.0, []
        for i in range(n):
            head += f[i]
            g.append(s * (H[i] * head + back[i]))
        top = max(g)
        f = [v / top for v in g]
    return top


if __name__ == "__main__":
    out = lambda *a: print(*a, flush=True)
    out("limits c_k, and t_c(k) = F(c_k)/2 of the random k-process (digits cut off, all certain)")
    limit = {}
    for k in range(3, 11):
        lo, hi, f, g = critical(0, k)
        limit[k] = (lo, hi)
        assert f > ONE                          # t_c(k) > 1/2
        out(f"  k = {k:2}   c_k = {show(lo, hi)}   t_c(k) = {show(f // 2, g // 2, 12)}")

    M = 13
    table = {(k - 1, k): (ONE, ONE) for k in range(3, M + 2)}      # no constraint: d t_c = 1
    for d in range(3, M + 1):
        for k in range(3, d + 1):
            table[d, k] = critical(d, k)[:2]
    out("d t_c(T_d,k) for k = 3, 4, 5, 6")
    for d in range(3, M + 1):
        out(f"  d = {d:3}  ", "  ".join(show(*table[d, k], 12) for k in range(3, min(d + 1, 7) if d < 6 else 7)))
    big = {}
    for d in (14, 20, 30, 50, 100, 1000):
        big[d] = [critical(d, k)[:2] for k in range(3, 7)]
        out(f"  d = {d:4} ", "  ".join(show(*v, 12) for v in big[d]))
    assert big[14][0][0] > rat(6, 5)[1] and table[13, 3][1] < rat(6, 5)[0]
    out("the bound 1.2/d for k = 3: true for d <= 13, false for d = 14")

    count = 0
    for (d, k), (lo, hi) in table.items():
        if k > d:
            continue
        assert table[d, k + 1][1] < lo                                            # Theorem 2, step in k
        assert (table[d - 1, k][0] * d > hi * (d - 1))                            # Theorem 2, step in d
        assert table[d - 1, k][1] < lo                                            # Theorem 3
        if k in limit:
            assert hi < limit[k][0]
        # Theorem 4: J is a rational number. P(Bin(d-1,p) >= k-1) is expanded in powers of p
        J = Fraction(0)
        for j in range(k - 1, d):
            for i in range(d - j):
                J += Fraction(2 * comb(d - 1, j) * comb(d - 1 - j, i) * (-1) ** i, d ** (i + j) * (i + j + 2))
        gap_lo, gap_hi, f = Fraction(lo - ONE, ONE), Fraction(hi - ONE, ONE), factorial
        assert gap_hi * (2 + gap_hi) >= (2 - Fraction(1, f(k - 1))) * (1 - Fraction(k - 1, f(k + 1))) * J
        assert k == 3 or gap_lo <= J * (1 + 4 * k * J)
        pi = Fraction(comb(d - 1, k - 1) * (d - 1) ** (d - k), d ** (d - 1))
        assert 2 * pi / (k + 1) <= J <= 2 * pi / (k + 1) * (1 + Fraction(1718281828, 10**9 * (k + 2))) * Fraction(k, k - 1)
        count += 1
    out(f"Theorems 2, 3 and 4 compared with certain bounds for all 3 <= k <= d <= {M}: {count} pairs, no contradiction")

    worst = max(abs(eigenvalue(d, k, table[d, k][0] / ONE) - 1) for d, k in ((3, 3), (7, 3), (13, 3), (6, 4), (9, 5)))
    assert worst < 1e-6
    out("largest eigenvalue at d t_c by a matrix method, five pairs: 1 up to an error below 1e-6")
