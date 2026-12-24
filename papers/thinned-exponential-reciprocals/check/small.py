"""Tests with exact integers and fractions, starting from the definition of the series. Standard library only.
  python3 small.py CERT CLAIMS       (the compiled programs cert.cpp and claims.cpp)
Tests, not parts of the proof, except for number 2: it checks the formula for h on which the certificates rest."""
import os
import random
import subprocess
import sys
from fractions import Fraction
from math import comb, factorial

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify import certify, table  # noqa: E402


def need(ok, text):
    if not ok:
        raise SystemExit("FAIL: " + text)


def signs(A, B, M):
    """k! [x^k] of 1 - sum_A x^a/a! + sum_B x^b/b! for k = 0..M; A and B are tests."""
    return [1] + [(-1 if A(k) else 0) if k % 2 else (1 if B(k) else 0) for k in range(1, M + 1)]


def extremal(N, M):
    return signs(lambda a: a < N, lambda b: b != N, M)


def reciprocal(e):
    """c_n = n! [x^n] of the reciprocal: c_n = -sum_k C(n,k) e_k c_(n-k)."""
    c = [1]
    for n in range(1, len(e)):
        row, s = 1, 0
        for k in range(1, n + 1):
            row = row * (n - k + 1) // k
            if e[k]:
                s -= e[k] * row * c[n - k]
        c.append(s)
    return c


def h_from_definition(N, i):
    """i! [x^i] (1 - e^x f) for i >= 1."""
    row, s = 1, 1
    e = extremal(N, i)
    for k in range(1, i + 1):
        row = row * (i - k + 1) // k
        s += e[k] * row
    return -s


# 1. the examples of README.md and of the paper
ex = reciprocal(extremal(2, 7))
need(ex == [1, 1, 2, 6, 23, 110, 629, 4186], f"example, gap 2: {ex}")
odd = reciprocal(signs(lambda a: a == 1, lambda b: True, 7))
need(odd[:5] == [1, 1, 1, 0, -7], f"example, gap 3: {odd}")
print("1. examples: gap 2 gives", *ex, "and gap 3 gives", *odd)

# 2. the formula for h, at all degrees used for N <= 40 and at a sample of degrees for larger N
count = 0
for N in list(range(2, 42, 2)) + list(range(80, 641, 80)):
    I = 16 * N + 50 if N <= 40 else 14 * N
    lines = table(N, I).splitlines()[1:]
    wrong = table(N, I, 2).splitlines()[1:]
    fact, noticed = 1, False
    for i in range(I + 1):
        fact *= max(i, 1)
        if N > 40 and i not in (N - 1, N, N + 1, N + 2, 2 * N, 3 * N + 7, I):
            continue
        exact = Fraction(h_from_definition(N, i) if i else 0, fact)
        lo, hi, e, rlo, rhi, g = map(int, lines[i].split())
        two = Fraction(2)
        need(lo * two**e <= exact <= hi * two**e and hi - lo <= 1, f"enclosure of h, N {N}, i {i}")
        need(rlo * two**g <= Fraction(1, fact) <= rhi * two**g and rhi - rlo <= 1, f"enclosure of 1/i!, N {N}, i {i}")
        lo, hi, e = map(int, wrong[i].split()[:3])
        noticed = noticed or not lo * two**e <= exact <= hi * two**e
        count += 1
    need(noticed, f"planted error in h not noticed, N {N}")
print(f"2. formula for h: {count} enclosures contain the exact value from the definition; planted error noticed")

# 3. the coefficients themselves
for N in range(2, 42, 2):
    M = min(14 * N + 20, 330)
    c = reciprocal(extremal(N, M))
    need(all(x == 1 for x in c[:N]) and c[N] == 2 and min(c) == 1, f"coefficients for N {N}")
N, M = 600, 1760
H = [0] * N + [h_from_definition(N, i) for i in range(N, M + 1)]
c = [1] * (M + 1)
for n in range(N, M + 1):
    b, s = comb(n, N), 1
    for i in range(N, n + 1):
        s += b * H[i] * c[n - i]
        b = b * (n - i) // (i + 1)
    c[n] = s
need(min(c) == 1 and min(c[N:]) > 1, "coefficients for N 600")
print("3. c_n >= 1 for N = 2..40 and n <= min(14 N + 20, 330), and for N = 600 and n <= 1760; c_N = 2")

# 4. other sets A, B, drawn with a fixed seed
random.seed(1)
for trial in range(600):
    gap = random.randrange(2, 16)
    pick = [k < gap or (k > gap and random.random() < 0.5) for k in range(61)]
    c = reciprocal(signs(lambda a: pick[a], lambda b: pick[b], 60))
    if gap % 2 == 0:
        need(min(c) >= 1, f"gap {gap}, {pick}")
    elif gap > 1:
        eps = 0 if pick[gap + 1] else 1
        need(c[gap + 1] == eps - 2 * gap - 1 and c[gap + 1] < 0, f"gap {gap}, {pick}")
print("4. 600 random pairs (A, B), n <= 60: all c_n >= 1 if the gap is even; the predicted negative number if it is odd")

# 5. the lower bounds of the certificate against exact fractions computed from f
for N in (2, 4, 6):
    V, q, last = certify(sys.argv[1], N)[0]
    V, q = [m * Fraction(2)**e for m, e in V], [m * Fraction(2)**e for m, e in q]
    I = 16 * N + 50
    f = [Fraction(x, factorial(k)) for k, x in enumerate(extremal(N, I))]
    G = []
    for i in range(I + 1):
        G.append(sum(V[l] / factorial(i - l) for l in range(min(i, len(V) - 1) + 1))
                 + sum(q[k] * G[i - k] for k in range(1, min(i, len(q) - 1) + 1)))
    Hx = [(i == 0) - sum(f[k] * G[i - k] for k in range(i + 1)) for i in range(I + 1)]     # H = 1 - f G
    need(all(x >= 0 for x in Hx) and all(G[i] >= Fraction(1, factorial(i)) for i in range(I + 1)), f"exact H, G for N {N}")
    for i, (a, b, u, v) in enumerate(last, I + 1 - len(last)):
        need(0 < a * Fraction(2)**b <= Hx[i] and 0 < u * Fraction(2)**v <= G[i], f"lower bounds, N {N}, i {i}")
print("5. certificates for N = 2, 4, 6: H = 1 - f G >= 0 and G >= exp(x) exactly, and all printed lower bounds are right")

# 6. the two claims of the hand proof at every degree below 7 N
for N, times in ((600, 1), (602, 1), (1000, 1), (600, 2)):
    run = subprocess.run([sys.argv[2]], input=table(N, 7 * N, times), capture_output=True, text=True)
    if times == 1:
        need(run.returncode == 0, "claims: " + run.stdout.strip())
        print("6.", run.stdout.strip())
    else:
        need(run.returncode == 1, "planted error in the claims not noticed")
print("   planted error in h noticed")
print("ALL SMALL TESTS PASS")
