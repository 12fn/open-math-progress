"""Certified signs of high differences of the areas under the arches of si and Ci.
Pure Python, integers only. Usage: python3 check.py [quick]     (quick: only orders up to 183, no A from k = 1)

All numbers are integers N standing for N / 2^M. Every quantity comes with a proven error bound.
 1. pi (Machin), log (atanh series), Euler's constant (gamma = Ein(n) - log n - E1(n), 0 < E1(n) < e^-n / n).
 2. Si(x) - pi/2 and Ci(x) by their power series at an exact rational point x, all rounding counted, rest bounded.
 3. A zero is enclosed by a sign change at x - d and x + d, d = 2^-(M-20).
    The zero of si number k is s + phi with s = (k - 1/2) pi, 0 < phi < pi/2 (PROOF.md, Section 1); the same with s = (k - 1) pi for Ci.
    So exactly one zero lies in (s, s + pi/2), and the bracket is tested to lie there.
 4. |cos z_k| = sin(z_k - s), |sin c_k| = sin(c_k - s); then sums, then differences: the error of an m-th difference is at most 2^m * (error of a term).
"""
import sys, math, time
QUICK = 'quick' in sys.argv
NA, NB = (20, 186) if QUICK else (397, 186)          # number of zeros of si and Ci
M = 260 if QUICK else 480                            # bits after the point

def atan_inv(q, B):                                  # arctan(1/q) * 2^B, error <= number of terms + 1
    t = (1 << B) // q; s = 0; n = 0
    while t: s += (-1) ** n * (t // (2 * n + 1)); t //= q * q; n += 1
    return s, 3 * n + 3
def pi_fix(B):
    a, ea = atan_inv(5, B); b, eb = atan_inv(239, B)
    return 16 * a - 4 * b, 16 * ea + 4 * eb
def atanh2(num, den, B):                             # 2 artanh(num/den) * 2^B for 0 <= num/den <= 1/3
    t = (num << B) // den; s = 0; n = 0; n2, d2 = num * num, den * den
    while t: s += t // (2 * n + 1); t = t * n2 // d2; n += 1
    return 2 * s, 2 * (3 * n + 5)
LN2 = {}
def log_fix(X, m, B):                                # log(X / 2^m) * 2^B
    if B not in LN2: LN2[B] = atanh2(1, 3, B)
    e = X.bit_length() - 1; p = 1 << e; k = e - m    # X/2^m = 2^k * (X/p), 1 <= X/p < 2
    v, ev = atanh2(X - p, X + p, B); l, el = LN2[B]
    return v + k * l, ev + abs(k) * el

def series(X, m, B, odd, divide=True):
    """sum over n (odd: 1,3,5,..; even: 2,4,6,..) of (-1)^(n//2) x^n/(n * n!) (divide) or x^n/n!, x = X/2^m > 0.
    Returns (S, E): |true * 2^B - S| <= E.  The term x^n/n! * 2^W lies in [t, t + e] at every step."""
    x = X / (1 << m); W = B + int(1.4427 * x) + 40; XX = X * X; sh = 2 * m
    if odd: n = 1; t = (X << W) >> m; e = 1
    else:   n = 2; t = ((XX << W) >> sh) // 2; e = 2
    S = E = 0
    while True:
        u = t // n if divide else t
        S += -u if (n // 2) & 1 else u; E += (e // n if divide else e) + 2
        if t == 0 and n > x + 2: break               # the terms decrease now and alternate: the rest is at most the next term <= e
        d = (n + 1) * (n + 2); t = (t * XX >> sh) // d; e = (e * XX >> sh) // d + 3; n += 2
    E += e + 1
    return S >> (W - B), (E >> (W - B)) + 2

def gamma_fix(B, more=0):
    n = B + more                                     # e^-n < 2^-B
    # Ein(n) = sum (-1)^(j-1) n^j/(j j!), all signs alternate: split into odd and even j by a direct loop
    W = B + int(1.4427 * n) + 40; t = n << W; e = 0; S = E = 0; j = 1
    while True:
        S += t // j if j & 1 else -(t // j); E += e // j + 2
        if t == 0 and j > n + 2: break
        t = t * n // (j + 1); e = e * n // (j + 1) + 2; j += 1
    E += e + 1; l, el = log_fix(n, 0, B)
    return (S >> (W - B)) - l, (E >> (W - B)) + 2 + el + 1

G = 30                                               # guard bits
PI, EPI = pi_fix(M + G); GAM, EGAM = gamma_fix(M + G)
def F(kind, X, m):                                   # si(x) or Ci(x) at x = X/2^m, scaled by 2^(M+G), with error bound
    B = M + G
    if kind == 'si': S, E = series(X, m, B, True); return S - PI // 2, E + EPI + 1
    S, E = series(X, m, B, False); l, el = log_fix(X, m, B)
    return GAM + l + S, E + el + EGAM

def sin_fix(T, B):                                   # sin(T/2^B) for 0 < T/2^B < 2
    return series(T, B, B, True, False)

def zero_value(kind, k):
    """returns (V, E): |cos z_k| or |sin c_k| times 2^M is within E of V"""
    B = M + G; twice = 2 * k - 1 if kind == 'si' else 2 * k - 2
    s = twice * PI // 2; es = twice * EPI + 1        # s_k
    sf = twice * math.pi / 2; x = 1.92645 if (kind, k) == ('si', 1) else .6165 if (kind, k) == ('Ci', 1) else sf + math.atan(1 / (sf + .5))
    X = int(x * 2 ** 60) << (M - 60)
    for _ in range(12):                              # Newton, only to find a candidate
        v, _e = F(kind, X, M); th = (X << G) - s     # x - s
        c, _e = sin_fix(PI // 2 - th, B)             # cos(x - s); si' = sin x / x = +-cos(x - s)/x, Ci' = cos x / x = +-cos(x - s)/x
        sg = 1 if (k % 2 if kind == 'si' else (k - 1) % 2 == 0) else -1
        step = sg * v * X // c                       # v / (c/x), scaled by 2^M
        X -= step
        if abs(step) < 8: break
    d = 1 << 20; lo, hi = X - d, X + d
    a, ea = F(kind, lo, M); b, eb = F(kind, hi, M)
    assert abs(a) > ea and abs(b) > eb and (a > 0) != (b > 0)             # certified sign change
    assert (lo << G) > s + es and (hi << G) < s - es + PI // 2 - EPI       # and it is the right zero
    th = (X << G) - s; v, ev = sin_fix(th, B)        # |sin'| <= 1
    return v >> G, d + ((es + ev) >> G) + 3

def show(v, e, w=24):                                # decimal string of v/2^M, cut off (the error e is printed by differences())
    q = abs(v) * 10 ** 40 >> M; s = f'{q:041d}'; s = s[:-40] + '.' + s[-40:]
    return ('-' if v < 0 else ' ') + s[:w]

def differences(name, a, first, marks):
    """a: list of (value, error). Certified signs of the differences of orders 0, 1, 2, .. at the first term; returns the first negative order."""
    V = [v for v, _ in a]; err = max(e for _, e in a); neg = None
    print(f'{name}: first term k = {first}')
    for m in range(len(V)):
        v = V[0]; e = err << m
        assert abs(v) > e, 'sign not certified'
        if m in marks or (v < 0 and neg is None): print(f'   order {m:3d}: {show(v, e)}   (error below 1e{math.floor(math.log10(e) - M * math.log10(2)) + 1})')
        if v < 0: neg = m; break
        V = [V[i] - V[i + 1] for i in range(len(V) - 1)]
    print(f'   signs of orders 0..{m} at the first term certified; first negative order: {neg}')
    return neg

if __name__ == '__main__':
    t0 = time.time()
    assert abs(PI / 2 ** (M + G) - math.pi) < 1e-15 and abs(GAM / 2 ** (M + G) - 0.5772156649015329) < 1e-15
    # the three constants again by other formulas (Gauss for pi, three logarithms for log 2, another n for gamma), equal within the certified errors
    a, b, c = (atan_inv(q, M + G) for q in (18, 57, 239)); assert abs(48 * a[0] + 32 * b[0] - 20 * c[0] - PI) <= 48 * a[1] + 32 * b[1] + 20 * c[1] + EPI
    a, b, c = (atanh2(1, q, M + G) for q in (26, 4801, 8749)); l, el = atanh2(1, 3, M + G)
    assert abs(9 * a[0] - b[0] + 4 * c[0] - l) <= 9 * a[1] + b[1] + 4 * c[1] + el and LN2[M + G] == (l, el)
    a, ea = gamma_fix(M + G, 37); assert abs(a - GAM) <= ea + EGAM
    ONE = 1 << M
    cz = [(ONE, 0)] + [zero_value('si', k) for k in range(1, NA + 1)]
    sc = [zero_value('Ci', k) for k in range(1, NB + 1)]
    A = [(cz[k][0] + cz[k + 1][0], cz[k][1] + cz[k + 1][1]) for k in range(NA)]
    B = [(sc[i][0] + sc[i + 1][0], sc[i][1] + sc[i + 1][1]) for i in range(NB - 1)]
    print('areas |A_0|, |A_1|, |A_2|, |A_3|:', *(show(*A[k], 12) for k in range(4)))
    print('areas |B_1|, |B_2|, |B_3|, |B_4|:', *(show(*B[k], 12) for k in range(4)))
    assert differences('|A_k|', A[:19], 0, (0, 1, 2, 5, 10, 15, 16)) == 17
    assert differences('|B_k|', B, 1, (0, 1, 2, 5, 10, 50, 100, 150, 182)) == 183
    if not QUICK: assert differences('|A_k|', A[1:], 1, (0, 1, 2, 5, 10, 50, 100, 200, 300, 393)) == 394
    # planted error: with |A_0| replaced by |A_0| + 0.21 the 17th difference must be positive
    v = sum((-1) ** j * math.comb(17, j) * (A[j][0] + (ONE * 21 // 100 if j == 0 else 0)) for j in range(18)); assert v > 0
    # the plain formula with binomial coefficients gives the same 17th difference
    v = sum((-1) ** j * math.comb(17, j) * A[j][0] for j in range(18)); assert v < 0; print('17th difference by the binomial sum:', show(v, 0))
    print('ALL CHECKS PASSED'); print(f'{time.time() - t0:.1f} seconds', file=sys.stderr)
