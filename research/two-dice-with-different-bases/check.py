"""Tests for README.md and PROOF.md. Standard library only. Exact fractions, except where "float" is printed.
Stops with a message at the first failure. A die is a list of probabilities; its faces are 0, 1, 2, ..."""
import random
import sys
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import gcd, pi, prod, sqrt

rnd = random.Random(51)


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def rolls(s, k):
    """The die with len(s)^k faces that is made of k rolls of s: the probabilities s^(k)."""
    out = [Q(1)]
    for _ in range(k):
        out = [x * y for x in out for y in s]
    return out


def rdie(n, zeros=0):
    w = [rnd.randint(1, 9) for _ in range(n)]
    for i in rnd.sample(range(n), zeros):
        w[i] = 0
    return [Q(x, sum(w)) for x in w]


def common(p, a, t, b, r):
    """Case 3 of Theorem 1: is there an r-sided die s with p = s^(a) and t = s^(b)? s is the leading digit of p."""
    m = r ** (a - 1)
    s = [sum(p[j * m:(j + 1) * m]) for j in range(r)]
    return p == rolls(s, a) and t == rolls(s, b)


# 1. case 3 against a direct comparison: a*b digits in base r from either die. This decides equality.
pairs = equal = 0
for r, a, b in [(2, 1, 2), (2, 2, 3), (3, 1, 2), (2, 1, 3), (2, 3, 2)]:
    for k in range(60):
        s = rdie(r, rnd.choice([0, 0, r - 2]))
        p = rolls(s, a) if k % 3 else rdie(r ** a, rnd.randint(0, r ** a - 2))
        t = rolls(s, b) if k % 2 else rdie(r ** b, rnd.randint(0, r ** b - 2))
        same = rolls(p, b) == rolls(t, a)
        need(same == common(p, a, t, b, r), f"equality criterion for r, a, b = {r}, {a}, {b}")
        pairs, equal = pairs + 1, equal + same
need(0 < equal < pairs, "both answers should occur")
print(f"1  equality criterion: {pairs} pairs of dice, {equal} of them equal")

# 2. the examples of the page
coin = [Q(1, 5), Q(4, 5)]
four = [Q(1, 25), Q(4, 25), Q(4, 25), Q(16, 25)]
need(four == rolls(coin, 2) and common(coin, 1, four, 2, 2), "coin and four-sided die")
need(not common(coin, 1, [Q(1, 10), Q(1, 10), Q(1, 5), Q(3, 5)], 2, 2), "coin and another four-sided die")
need(common(rolls(coin, 2), 2, rolls(coin, 3), 3, 2), "4 and 8 sides, blocks of one coin")
need(Q(1, 3 - 1) == Q(2, 5 - 1) == Q(1, 2), "both dice always show the middle face")
small = [Q(1, 3), Q(2, 3), 0, 0]
big = rolls(small, 2)
need({j: x for j, x in enumerate(big) if x} == {0: Q(1, 9), 1: Q(2, 9), 4: Q(2, 9), 5: Q(4, 9)}, "16-sided die")
need(common(small, 1, big, 2, 4), "4 and 16 sides are equal")
print("2  examples: right; the 16-sided die has the faces 0, 1, 4, 5 with 1/9, 2/9, 2/9, 4/9")

# 3. when the authors' remark is right: every set of possible faces, for r^b < r^a and r^b possible faces of the big die
count = seen = 0
for r, a, b in [(2, 2, 1), (2, 3, 1), (2, 3, 2), (3, 2, 1), (4, 2, 1), (4, 3, 1), (4, 3, 2), (9, 2, 1)]:
    for mask in product([0, 1], repeat=r):
        faces = [j for j in range(r) if mask[j]]
        if len(faces) < 2 or len(faces) ** a != r ** b:
            continue
        P = [sum(d * r ** i for i, d in enumerate(w)) for w in product(faces, repeat=a)]
        need(len(faces) ** b < r ** b, "the small die has an impossible face")
        need(max(P) >= r ** b, "the big die has a possible face beyond the small die")
        count += 1
        seen += (r, a, b) == (4, 2, 1)
need(seen == 6 and count > 6, "the remark was tested")
print(f"3  the remark on dice with impossible faces: {count} sets of possible faces, none against the page")

# 4. common root: q^s = u^t with s, t coprime gives q = r^t, u = r^s
for q in range(2, 130):
    for u in range(2, 130):
        hits = [(s, t) for s in range(1, 8) for t in range(1, 8) if gcd(s, t) == 1 and q ** s == u ** t]
        need(len(hits) <= 1, "one reduced pair")
        for s, t in hits:
            need(any(r ** t == q and r ** s == u for r in range(2, 130)), f"common root of {q} and {u}")
print("4  common root: all pairs up to 129")

# 5. float: Step 1 of Section 3 as an identity. |E e(NX)| = |E e(N/q^m I_m)| |Phi(N/q^m)|
def e(x):
    return exp(2j * pi * x)


def Phi(p, t):
    z, q = 1, len(p)
    for i in range(1, 70):
        z *= sum(float(x) * e(j * t / q ** i) for j, x in enumerate(p))
    return z


for _ in range(150):
    q = rnd.randint(2, 5)
    p, N, m = rdie(q, rnd.randint(0, q - 2)), rnd.randint(1, 3000), rnd.randint(0, 4)
    I = sum(float(x) * e(N * i / q ** m) for i, x in enumerate(rolls(p, m)))
    need(abs(abs(Phi(p, N)) - abs(I * Phi(p, N / q ** m))) < 1e-9, "Fourier identity")
print("5  float: the Fourier identity holds in 150 random cases")

# 6. the overlap over 2^n equal intervals. Exact lower and upper bounds, from finitely many digits
def cdf(p, k, D, digits):
    """Exact numbers lo <= F(k/D) <= hi."""
    F, W, q = Q(0), Q(1), len(p)
    for _ in range(digits):
        d, k = divmod(k * q, D)
        if d == q:                   # only for k = D
            return Q(1), Q(1)
        F, W = F + W * sum(p[:d]), W * p[d]
    return F, F + W


def overlap(p, t, n, digits=36):
    D, tot = 2 ** n, [Q(0), Q(0)]
    A, B = ([cdf(x, k, D, digits) for k in range(D + 1)] for x in (p, t))
    for k in range(D):
        lo = min(max(0, A[k + 1][0] - A[k][1]), max(0, B[k + 1][0] - B[k][1]))
        hi = min(A[k + 1][1] - A[k][0], B[k + 1][1] - B[k][0])
        tot = [tot[0] + lo, tot[1] + hi]
    return tot


three = [Q(1, 10), Q(1, 5), Q(7, 10)]
old, line = Q(1), []
for n in range(1, 8):
    lo, hi = overlap(coin, three, n)
    need(lo <= hi < lo + Q(1, 1000), "the bounds are close")
    need(lo <= old, "the overlap never rises")
    old = hi
    line.append(f"{float(hi):.3f}")
need(old < Q(3, 5), "the overlap has fallen below 3/5")
print("6  overlap, coin (1/5, 4/5) and three-sided die (1/10, 1/5, 7/10), n = 1 to 7:", " ".join(line))

# 7. Section 5 for two dice with Q sides, n rolls: overlap <= (sum of sqrt(p_j t_j))^n. Float square roots
for _ in range(40):
    q = rnd.randint(2, 5)
    p, t = rdie(q, rnd.randint(0, q - 2)), rdie(q, rnd.randint(0, q - 2))
    rho = sum(sqrt(x * y) for x, y in zip(p, t))
    need(p == t or rho < 1, "rho < 1 for different dice")
    for n in range(1, 6):
        need(sum(map(min, rolls(p, n), rolls(t, n))) <= rho ** n + 1e-12, "overlap <= rho^n")
print("7  float: the bound rho^n for two dice of the same size holds for 40 pairs, n = 1 to 5")

# 8. arc length: (2 - sqrt 2) S_n <= 2 - L_n <= S_n <= rho^n, and the gain in one step
for p in (coin, [Q(3, 10), Q(7, 10)], [Q(1, 5), Q(3, 10), Q(1, 2)], [Q(1, 2), Q(0), Q(1, 2)]):
    q, before = len(p), None
    rho = sum(sqrt(x / q) for x in p)
    for n in range(1, 9):
        P = rolls(p, n)
        S = sum(min(x, Q(1, q ** n)) for x in P)
        L = sum(sqrt(q ** (-2 * n) + float(x) ** 2) for x in P)
        need((2 - sqrt(2)) * S - 1e-12 <= 2 - L <= S + 1e-12 and S <= rho ** n + 1e-12, "arc length bounds")
        need(before is None or -1e-12 <= L - before <= rho ** (n - 1) + 1e-12, "gain in one step")
        before = L
    print("8  float: die", " ".join(map(str, p)), f"  rho = {rho:.4f}   n = 8:  2 - L = {2 - L:.4f}   S = {float(S):.4f}   rho^n = {rho ** 8:.4f}")
print("ALL TESTS PASS")
