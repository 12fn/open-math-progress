"""Exact integer checks for the page on Connell sums. Standard library only, about 15 seconds.

S = {0} and the partial sums of the Connell sequence 1 | 2 4 | 5 7 9 | 10 12 14 16 | ...
E(k) = sum of the first k blocks."""
import random
from bisect import bisect_left, bisect_right
from math import isqrt


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)


def E(k):
    v = 3 * k**4 + 2 * k**3 + 3 * k * k + 4 * k
    need(v % 12 == 0, "E(k) is an integer")
    return v // 12


# 1. The sequence, its formula and the block formula of PROOF.md, Section 1
seq, last = [], 0
for row in range(1, 200):
    seq += [last + 1 + 2 * i for i in range(row)]
    last = seq[-1]
need(seq == [2 * n - (1 + isqrt(8 * n - 7)) // 2 for n in range(1, len(seq) + 1)], "formula for the Connell sequence")
S = [0]
for c in seq:
    S.append(S[-1] + c)
blocks = [0] + [E(q) + j * q * q + j * j for q in range(199) for j in range(1, q + 2)]
need(blocks == S, "block formula")
print("Connell sequence:", *seq[:12])
print("Connell sums:    ", *S[1:13])

# 2. The example: 37 is not a sum of three, but of four
T = [s for s in S if s <= 37]
need(not any(a + b + c == 37 for a in T for b in T for c in T), "37 is not a sum of at most three")
print("37 =", *next((a, b, c, d) for a in T[::-1] for b in T[::-1] for c in T for d in T
                    if a >= b >= c >= d and a + b + c + d == 37))

# 3. Every N <= 25,000,000, with big integers as sets of bits
B = 25_000_000
T = [0]
k = 1
while T[-1] <= B:
    for i in range(k):
        T.append(T[-1] + (k - 1)**2 + 1 + 2 * i)
    k += 1
T = [t for t in T if t <= B]
full = (1 << (B + 1)) - 1
cur = 0
for t in T:
    cur |= 1 << t
TWELVE = [37, 49, 55, 61, 96, 113, 134, 171, 228, 318, 344, 599]
for h in (2, 3, 4):
    nxt = 0
    for t in T:
        nxt |= cur << t
    cur = nxt & full
    miss = full & ~cur
    print(f"N <= {B}: {bin(miss).count('1')} numbers are not a sum of at most {h}")
    if h == 3:
        need([i for i in range(1000) if miss >> i & 1] == TWELVE and miss.bit_length() == 600, "the twelve numbers")
need(miss == 0, "four terms up to B")
print("the twelve numbers that need four:", *TWELVE)


# 4. From three terms up to B to four terms up to E(k) (PROOF.md, Section 4)
def reach(bound):
    k = isqrt(bound - 600)
    need(k * k + 600 <= bound < (k + 1)**2 + 600, "choice of k")
    return k, E(k)


N0 = 4 * E(3400) + 3 * 3400**3
for bound in (B, 16 * 10**9):
    k, e = reach(bound)
    need(e >= N0, "covers N0")
    print(f"three terms up to {bound}, except the twelve, give four terms up to E({k}) = {e}")
print("N0 =", N0)

# 5. The size conditions of Section 3 for all even q from 3400 to 60,000
Es = [E(k) for k in range(20000)]
for q in range(3400, 60001, 2):
    Y = 9 * q**3 + 53 * q * q + 88 * q + 36
    hi, lo = bisect_left(Es, Y), bisect_left(Es, q**3 - q * q)
    need(9 * hi * hi <= (q - 3) * (q - 1), "three elements in each interval")
    need(lo >= 600 and lo**3 - lo * lo + lo > 8 * q * q, "at most one block boundary")
    need(E(q + 2) - E(q) == 2 * q**3 + 7 * q * q + 11 * q + 7, "E(q+2) - E(q)")
print("size conditions hold for even q from 3400 to 60000")


# 6. The four-square step, all cases for small q by plain search
def four(b, a):
    r = isqrt(a)
    for x in range(r + 1):
        for y in range(x, r + 1):
            for z in range(y, r + 1):
                w = b - x - y - z
                if w >= z and x * x + y * y + z * z + w * w == a:
                    return x, y, z, w


def admissible(b, a):
    return b * b <= 4 * a and 3 * a < b * b + 2 * b + 4 and ((a % 2 and b % 2) or (b % 4 == 2 and a % 2 == 0 and a % 8))


cases = 0
for q in range(1, 17):
    for b in range(1, 2 * q + 1):
        for a in range(b * b // 4, (b * b + 2 * b + 3) // 3 + 1):
            if admissible(b, a):
                s = four(b, a)
                need(s is not None and max(s) <= q + 1, f"four squares q={q} b={b} a={a}")
                cases += 1
print("lemma confirmed by plain search in", cases, "cases with q <= 16")


# 7. The whole proof as an algorithm: five explicit terms for random large N
def three_squares(n, rnd):
    r = isqrt(n)
    while True:
        x = rnd.randint(0, r)
        m = n - x * x
        y = rnd.randint(0, isqrt(m))
        z = isqrt(m - y * y)
        if x * x + y * y + z * z == n:
            return x, y, z


def lemma_terms(b, a, rnd):
    if b % 2:
        x, y, z = three_squares(4 * a - b * b, rnd)
        if (b + x + y + z) % 4:
            z = -z
    else:
        x, y, z = (2 * v for v in three_squares(a - b * b // 4, rnd))
    t = (b + x + y + z, b + x - y - z, b - x + y - z, b - x - y + z)
    need(all(v % 4 == 0 for v in t), "t is an integer")
    return [v // 4 for v in t]


def elements(lo, hi):
    """all elements of S in [lo, hi]"""
    k = 0
    while E(k + 1) < lo:
        k += 1
    out = []
    while E(k) <= hi:
        out += [v for v in (E(k) + j * k * k + j * j for j in range(k + 1)) if lo <= v <= hi]
        k += 1
    return out


def five(N, rnd):
    q = 3400
    while 4 * E(q + 2) + 3 * (q + 2)**3 <= N:
        q += 2
    T = N - 4 * E(q)
    for b in range(2 * q - 8, 2 * q):
        lo, hi = T - b * q * q - (b * b + 2 * b + 3) // 3, T - b * q * q - (b * b + 3) // 4
        for y in elements(lo, hi):
            a = T - b * q * q - y
            if admissible(b, a):
                ts = lemma_terms(b, a, rnd)
                need(all(0 <= t <= q + 1 for t in ts), "0 <= t <= q+1")
                terms = [y] + [E(q) + t * q * q + t * t for t in ts]
                need(sum(terms) == N, "sum of the five terms")
                return terms
    need(False, f"five terms for {N}")


rnd = random.Random(7)
print("N0 is the sum of", *five(N0, rnd))
for N in [N0 + i for i in range(1, 40)] + [rnd.randrange(N0, 40 * N0) for _ in range(60)]:
    five(N, rnd)
print("five explicit terms by the method of the proof: 100 numbers from N0 on")
print("ALL CHECKS PASS")
