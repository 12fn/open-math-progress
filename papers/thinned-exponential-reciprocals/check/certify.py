"""Certificates for N = 2m = 2, 4, ..., 640 (Lemma 7 of the paper), with exact integers. Standard library only.

  python3 certify.py CERT            all 320 certificates, then the planted errors
  python3 certify.py CERT N1 N2      only the even N from N1 to N2

CERT is the compiled program cert.cpp. For each N this script
  1. computes i! h_i with exact integers and encloses h_i and 1/i!  (function table),
  2. gives the enclosures to CERT, which shows H_i >= 0, G_i >= 0 (i <= I) and G_i >= 1/i! (N <= i <= I),
  3. shows the same for all i > I with integers of 300 bits  (function tail).
"""
import subprocess
import sys

BITS = 300


def table(N, I, times=1):
    """Lines hlo hhi e rlo rhi g. Exact: i! h_i = C(i,N) - W_i, W_i = sum over odd o > N of C(i,o) = sum over k >= N of C(i-1,k).
    times = 2 doubles W_i. This is a planted error."""
    out = [f"{N} {I}"]
    fact = 1       # i!
    c = 0          # C(i, N)
    d = 0          # C(i-2, N-1)
    w = 0          # W_i
    for i in range(I + 1):
        if i >= 1:
            fact *= i
        c = 0 if i < N else 1 if i == N else c * i // (i - N)
        if i >= 2:
            n = i - 2
            d = 0 if n < N - 1 else 1 if n == N - 1 else d * n // (n - N + 1)
            w = 2 * w + d
        out.append(enclose(c - times * w, fact) + " " + enclose(1, fact))
    return "\n".join(out) + "\n"


def enclose(a, b):
    """lo, hi, e with lo*2^e <= a/b <= hi*2^e and |lo|, |hi| < 2^62."""
    if a == 0:
        return "0 0 0"
    s = 61 - (abs(a).bit_length() - b.bit_length())
    if s >= 0:
        a <<= s
    else:
        b <<= -s
    lo, hi = a // b, -(-a // b)
    require(abs(lo) < 2**62 and abs(hi) < 2**62, "size of a mantissa")
    return f"{lo} {hi} {-s}"


def require(ok, text):
    if not ok:
        raise ArithmeticError(text)


# nonnegative numbers (m, e) = m * 2^e with at most 300 bits; DOWN and UP are the two directions of rounding
def down(m, e):
    k = m.bit_length() - BITS
    return (m >> k, e + k) if k > 0 else (m, e)


def up(m, e):
    k = m.bit_length() - BITS
    return (-(-m >> k), e + k) if k > 0 else (m, e)


def mul(a, b, rnd):
    return rnd(a[0] * b[0], a[1] + b[1])


def add(a, b, rnd):
    if a[0] == 0 or b[0] == 0:
        return b if a[0] == 0 else a
    if a[1] < b[1]:
        a, b = b, a
    if a[1] - b[1] > 2000:                      # b < 2^(b[1]+302) is below 2^(a[1]-400)
        return a if rnd is down else up((a[0] << 400) + 1, a[1] - 400)
    return rnd((a[0] << (a[1] - b[1])) + b[0], b[1])


def at_least(a, b):
    g = min(a[1], b[1])
    return a[0] << (a[1] - g) >= b[0] << (b[1] - g)


def power(a, n, rnd):
    r = (1, 0)
    while n:
        if n & 1:
            r = mul(r, a, rnd)
        a = mul(a, a, rnd)
        n >>= 1
    return r


def log2(a):
    from math import log2 as f
    k = max(0, a[0].bit_length() - 60)
    return f(a[0] >> k) + a[1] + k


def tail(I, D, Q, V, q, last):
    """V: all V_l, q: all q_k (exact); last: lower bounds of H_i, G_i for I-Q <= i <= I.
    Returns lambda/1, log2 w and log2 of the bound at I+1, or raises ArithmeticError."""
    require(I >= D and I >= Q and len(V) == D + 1 and len(q) == Q + 1 and len(last) == Q + 1, "shape")
    require(V[0] == (1, 0) and q[0][0] == 0 and all(m >= 0 for m, e in q), "V_0 = 1, q_0 = 0, q >= 0")

    def at(lam):                                # lower bound of sum q_k lambda^k
        p, s = (1, 0), (0, 0)
        for k in range(1, Q + 1):
            p = mul(p, lam, down)
            if q[k][0]:
                s = add(s, mul(p, q[k], down), down)
        return s
    lo, hi = 1, 10**4 << 20                     # lambda = hi / 2^20, found by bisection
    while hi - lo > max(1, lo >> 12):
        mid = (lo + hi) // 2
        if at_least(at((mid, -20)), (2, 0)):
            hi = mid
        else:
            lo = mid
    lam = (hi, -20)
    require(at_least(at(lam), (2, 0)), "sum q_k lambda^k >= 2")
    # w = min of lambda^i H_i and lambda^i G_i over the last Q+1 indices
    r, w = power(lam, I - Q, down), None
    for hm, he, gm, ge in last:
        for x in ((hm, he), (gm, ge)):
            require(x[0] > 0, "last values positive")
            y = mul(r, x, down)
            if w is None or at_least(w, y):
                w = y
        r = mul(r, lam, down)
    # T = lambda^(I+1) * sum |V_l| 2^(I+1-l)/(I+1-l)!
    fact = 1
    for i in range(1, I + 2):
        fact *= i
    s = (0, 0)
    for l in range(D + 1):                      # here fact = (I+1-l)!
        m, e = V[l]
        if m:
            k = fact.bit_length() + BITS
            s = add(s, up(-(-(abs(m) << k) // fact), e + I + 1 - l - k), up)
        fact //= I + 1 - l
    T = mul(s, power(lam, I + 1, up), up)
    require(at_least(w, T), "tail bound <= w")
    require((I + 2 - D) << 20 >= 2 * hi, "tail bound decreases")
    return hi / 2**20, log2(w), log2(T)


def certify(prog, N, times=1, cut=None, length=None, change=None):
    """One certificate. Returns the line for the log. The last four arguments are for planted errors."""
    small = N <= 40
    I = length or (16 * N + 50 if small else 14 * N)
    D = cut or 7 * N // 2 + (2 if small else 0)
    Q = 5 * N + (5 if small else 0)
    run = subprocess.run([prog, str(D), str(Q), "20", "1" if small else "0"], input=table(N, I, times),
                         capture_output=True, text=True)
    lines = run.stdout.splitlines()
    require(run.returncode == 0, lines[-1] if lines else f"cert stopped with code {run.returncode}")
    rows = [tuple(map(int, x.split())) for x in lines]
    require(rows[0] == (D, Q) and len(rows) == 1 + (D + 1) + 2 * (Q + 1), "shape of the output")
    V, q, last = rows[1:D + 2], rows[D + 2:D + Q + 3], rows[D + Q + 3:]
    if change:
        change(V, q, last)
    lam, w, T = tail(I, D, Q, V, q, last)
    return (V, q, last), f"N {N}: H, G >= 0 and G >= exp(x) for i <= {I}; D {D}, Q {Q}, lambda {lam:.3f}, " \
        f"log2 w {w:.1f} >= log2 T {T:.1f}: certified"


def planted(prog):
    """Wrong input must be refused."""
    def smaller(V, q, last):
        last[7] = (last[7][0], last[7][1] - 40000) + last[7][2:]

    def zero(V, q, last):
        last[3] = last[3][:2] + (0, 0)

    def negative(V, q, last):
        q[-1] = (-1, q[-1][1])

    def larger(V, q, last):
        V[5] = (1, 60000)
    cases = [("odd part of h doubled", N, dict(times=2)) for N in (2, 8, 20, 40, 42, 60, 100)]
    cases += [("V cut at 2.2 N", N, dict(cut=11 * N // 5)) for N in (20, 40, 60, 100)]
    cases += [("one V_l too large in the tail", 60, dict(change=larger)), ("one H_i too small", 60, dict(change=smaller)),
              ("one G_i zero", 60, dict(change=zero)), ("one q_k negative", 60, dict(change=negative)),
              ("finite part too short", 100, dict(length=501))]
    for name, N, args in cases:
        try:
            certify(prog, N, **args)
        except ArithmeticError as error:
            print(f"planted error, N {N}, {name}: refused ({error})")
        else:
            raise SystemExit(f"FAIL: planted error not noticed: N {N}, {name}")


def main():
    prog = sys.argv[1]
    first, last = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (2, 640)
    done = 0
    for N in range(first, last + 1, 2):
        try:
            print(certify(prog, N)[1], flush=True)
        except ArithmeticError as error:
            raise SystemExit(f"FAIL: N {N}: {error}")
        done += 1
    if len(sys.argv) <= 3:
        planted(prog)
    print(f"{done} of {len(range(first, last + 1, 2))} certificates are good")


if __name__ == "__main__":
    main()
