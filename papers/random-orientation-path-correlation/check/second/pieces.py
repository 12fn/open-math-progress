"""Second program for n = 11..59 (or up to the number given), together with ../grid.cpp, which covers x = -n ln y <= 8.5. Here 1/2 <= y <= exp(-8.4/n).
H_n(y) = (4y t_n - 3 f_n^2)/y^(3n-6) is an integer polynomial. Write H = P - N, where P and N have no negative coefficient. Then H >= P(a) - N(b) on [a,b].
The polynomials are computed as integers, at y = 2^BITS. P(a) is rounded down and N(b) up, in integers, with 64 bits after the point."""
import sys
from math import comb, exp

BITS, FRAC, GRID = 1200, 64, 40            # coefficients below 2^(BITS-1); cells begin and end at multiples of 2^-GRID


def need(ok, what):
    if not ok:
        raise SystemExit("NOT VERIFIED: " + what)


def coefficients(v):
    sign, v, out, carry, size = (-1 if v < 0 else 1), abs(v), [], 0, BITS // 8
    raw = v.to_bytes(v.bit_length() // 8 + 1 + size, "little")
    for i in range(0, len(raw), size):
        c = int.from_bytes(raw[i:i + size], "little") + carry
        carry = int(c >= 1 << (BITS - 1))
        out.append(sign * (c - (carry << BITS)))
    need(carry == 0 and max(abs(c) for c in out) < 1 << (BITS - 8), "size of the coefficients")
    while out[-1] == 0:
        out.pop()
    return out


def lower(P, a):
    v = 0
    for c in reversed(P):
        v = (v * a >> GRID) + c
    return v


def upper(N, b):
    v = 0
    for c in reversed(N):
        v = -(-v * b >> GRID) + c
    return v


top = 59 if len(sys.argv) < 2 else int(sys.argv[1])
d, f = [0, 1], [0, 0]
for k in range(2, top + 1):
    d.append(1 - sum(comb(k - 1, i - 1) * (d[i] << (BITS * i * (k - i))) for i in range(1, k)))
for n in range(2, top + 1):
    f.append(sum(comb(n - 2, k - 1) * (d[k] << (BITS * k * (n - k))) for k in range(1, n)))
total = 0
for n in range(11, top + 1):
    t = sum(comb(n - 3, k - 1) * ((d[k] * f[n - k]) << (BITS * k * (n - k))) for k in range(1, n - 1))
    c = coefficients((t << (BITS + 2)) - 3 * f[n] ** 2)
    need(not any(c[:3 * n - 6]) and sum(c) == 1, "factor y^(3n-6), and value 1 at y = 1")
    P, N = [max(z, 0) << FRAC for z in c[3 * n - 6:]], [max(-z, 0) << FRAC for z in c[3 * n - 6:]]
    a, end, step, cells = 1 << (GRID - 1), int(exp(-8.4 / n) * 2 ** GRID), 1 << (GRID - 8), 0
    while a < end:
        b = min(a + step, end)
        if lower(P, a) > upper(N, b):
            a, cells, step = b, cells + 1, step * 3 // 2
        else:
            step //= 2
            need(step > 1 << 8, "n = %d" % n)
    total += cells
    if cells == 0:
        print("n=%d: exp(-8.4/n) < 1/2, nothing left" % n)
    elif n in (13, 20, 30, 40, 50, 60, 70, top):
        print("n=%d: H_n > 0 for 1/2 <= y <= %.6f, cells %d" % (n, end / 2 ** GRID, cells), flush=True)
print("VERIFIED for n = 11..%d, cells %d" % (top, total))
