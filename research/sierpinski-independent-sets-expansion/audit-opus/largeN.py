# Rigorous-in-principle bracket of z_N from (4) for large N (lower bound maximised over r,
# upper bound is r-free), then fit N^3 (z - F_N).
import math, sys
from decimal import Decimal, getcontext
getcontext().prec = 45
D = Decimal
KMAX = 90

def Ilist(n):
    I = [1, 1]
    for m in range(2, n + 1): I.append(I[-1] + (m - 1) * I[-2])
    return I

IL = Ilist(4200)
LN2 = D(2).ln()

def bounds(N):
    lI = [D(IL[N - k]).ln() for k in range(min(N, KMAX) + 1)]
    up = D(sum(math.comb(N, k) * IL[N - k] ** 2 for k in range(N + 1))).ln() if N <= 600 else None
    if up is None:  # truncated sum: terms beyond KMAX <= I_N^2 / k!, negligible at 45 digits
        s = sum(D(math.comb(N, k)) * (D(IL[N - k]) / D(IL[N])) ** 2 for k in range(KMAX + 1))
        up = 2 * lI[0] + s.ln()
    def lo(r):
        p = r * r / (1 + r * r); lr = r.ln(); q = 1 - p
        Eh = D(0)
        for k in range(len(lI)):
            Eh += D(math.comb(N, k)) * p ** k * q ** (N - k) * (lI[k] - lI[0] - k * lr)
        return 2 * lI[0] + N * (1 + r * r).ln() + 2 * Eh
    # golden section on r in [0.3, 2] * N^-1/2
    t = D(N).sqrt() ** -1
    a, b = D('0.3') * t, D('2') * t
    g = (D(5).sqrt() - 1) / 2
    c, d = b - g * (b - a), a + g * (b - a); fc, fd = lo(c), lo(d)
    for _ in range(70):
        if fc > fd: b, d, fd = d, c, fc; c = b - g * (b - a); fc = lo(c)
        else: a, c, fc = c, d, fd; d = a + g * (b - a); fd = lo(d)
    best = max(fc, fd)
    # also the proof's choice r = t e^{-t/2}
    lpf = lo(t * (-t / 2).exp())
    return best / N ** 2, up / N ** 2, lpf / N ** 2

def F(N):
    N = D(N); s = N.sqrt()
    return (N.ln() - 1) / N + 2 / (N * s) + (D('0.5') - LN2) / N ** 2 - D(5) / (12 * N * N * s) + D(17) / (48 * N ** 3)

if __name__ == '__main__':
    Ns = list(range(10, 401)) + [600, 1000, 2000, 4096]
    rows = []
    for N in Ns:
        lo, hi, lpf = bounds(N)
        f = F(N)
        N3 = D(N) ** 3
        rows.append((N, N3 * (lo - f), N3 * (hi - f), N3 * (lpf - f)))
        print(N, f"{float(N3*(lo-f)):.9f} {float(N3*(hi-f)):.9f} proof-r-lower {float(N3*(lpf-f)):.9f}", flush=True)
