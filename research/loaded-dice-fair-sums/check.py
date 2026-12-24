"""Loaded dice with the sum of fair dice: exact checks for README.md and PROOF.md.
Standard Python only. Numbers a_0 + a_1 z + ... with z = exp(2 pi i/k) are kept as integer lists. A number is zero exactly if the
cyclotomic polynomial divides the list. All other signs come from rational bounds. No floating-point number decides anything.
Run: python3 check.py            (about seven seconds)"""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement as multisets
from math import gcd, factorial


# ---------- rational bounds for pi and the cosine ----------
def arctan_inverse(q, terms):
    s = sum(F((-1)**i, (2 * i + 1) * q**(2 * i + 1)) for i in range(terms))
    return s, F(1, (2 * terms + 1) * q**(2 * terms + 1))          # alternating series: value and error bound


u, eu = arctan_inverse(5, 40)
v, ev = arctan_inverse(239, 15)
PI, PI_ERR = 16 * u - 4 * v, 16 * eu + 4 * ev
SCALE = 10**45


def cosine(p, q):
    """integers lo, hi with lo <= 10^45 cos(2 pi p/q) <= hi"""
    p %= q
    if 2 * p > q:
        p = q - p
    x = F(round(2 * PI * F(p, q) * SCALE), SCALE)
    s = sum(F((-1)**i) * x**(2 * i) / factorial(2 * i) for i in range(35))
    err = x**70 / factorial(70) + 2 * PI_ERR + F(2, SCALE)        # Taylor, error of pi, rounding of x
    return (s - err) * SCALE // 1, -(-(s + err) * SCALE // 1)


def cyclotomic(k):
    """coefficients of the k-th cyclotomic polynomial, lowest first"""
    f = [-1] + [0] * (k - 1) + [1]
    for d in range(1, k):
        if k % d == 0:
            g, q = cyclotomic(d), []
            f = f[:]
            for i in range(len(f) - len(g), -1, -1):
                c = f[i + len(g) - 1]
                q.append(c)
                for t, e in enumerate(g):
                    f[i + t] -= c * e
            assert not any(f)
            f = q[::-1]
    return f


class Field:
    def __init__(self, k):
        self.k, self.n = k, (k - 1) // 2
        self.phi = cyclotomic(k)
        self.cos = [cosine(i, k) for i in range(k)]

    def is_zero(self, a):
        a, g = a[:], self.phi
        for i in range(self.k - len(g), -1, -1):
            c = a[i + len(g) - 1]
            if c:
                for t, e in enumerate(g):
                    a[i + t] -= c * e
        return not any(a)

    def sign(self, a):
        """sign of a real number a"""
        if self.is_zero(a):
            return 0
        lo = sum(c * self.cos[i][0 if c > 0 else 1] for i, c in enumerate(a))
        hi = sum(c * self.cos[i][1 if c > 0 else 0] for i, c in enumerate(a))
        assert lo > 0 or hi < 0, "bounds too weak"
        return 1 if lo > 0 else -1

    def value(self, a):
        return sum(c * (self.cos[i][0] + self.cos[i][1]) for i, c in enumerate(a)) / (2 * SCALE)

    def integer(self, c):
        return [c] + [0] * (self.k - 1)

    def times_q(self, poly, j):
        """poly times q_j = 1 - (z^j + z^-j) x + x^2"""
        k, zero = self.k, [0] * self.k
        P = [zero, zero] + poly + [zero, zero]
        return [[P[i + 2][t] - P[i + 1][(t - j) % k] - P[i + 1][(t + j) % k] + P[i][t] for t in range(k)]
                for i in range(len(poly) + 2)]

    def die(self, m):
        """the polynomial with the exponents m_1, ..., m_n, times 1 + x if k is even"""
        P = [self.integer(1)] * (2 if self.k % 2 == 0 else 1)
        for j, e in enumerate(m, 1):
            for _ in range(e):
                P = self.times_q(P, j)
        return P

    def smallest_sign(self, m):
        s = 1
        for a in self.die(m)[:(self.k + 1) // 2]:                 # palindromic
            s = min(s, self.sign(a))
            if s < 0:
                break
        return s

    def swap(self, i, j):
        """exponents of C q_i / q_j"""
        return tuple(1 + (t == i) - (t == j) for t in range(1, self.n + 1))


def times(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def power(a, r):
    p = [1]
    for _ in range(r):
        p = times(p, a)
    return p


planted = 0


def must_fail(statement):
    global planted
    assert not statement
    planted += 1


# ---------- 1. the examples of the README ----------
A = [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1]
B = [1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1]
assert (sum(A), sum(B)) == (8, 18) and times(A, B) == power([1] * 12, 2)
T3 = ([1, 0, 0, 1] * 3, B, [1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1])
assert [sum(t) for t in T3] == [6, 18, 16] and times(times(*T3[:2]), T3[2]) == power([1] * 12, 3)
must_fail(times(A, A) == power([1] * 12, 2))
must_fail(times(A[:4] + [1] + A[5:], B) == power([1] * 12, 2))
print("1. twelve sides: weights", A, "of 8 and", B, "of 18 give the sum of two fair dice")
print("   three dice with the sums of weights 6, 18, 16 give the sum of three fair dice")


class R5:
    """a + b sqrt(5)"""
    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = o if isinstance(o, R5) else R5(o)
        return R5(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, R5) else R5(o)
        return R5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def nonnegative(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return True
        return a * a >= 5 * b * b if a >= 0 else b >= 0 and 5 * b * b >= a * a

    def __eq__(self, o):
        o = o if isinstance(o, R5) else R5(o)
        return (self.a, self.b) == (o.a, o.b)


s, t = R5(F(1, 4), F(-1, 20)), R5(0, F(1, 10))
E10 = [s, R5(0), t, R5(0), s, s, R5(0), t, R5(0), s]
half = [R5(F(1, 20), F(1, 100)), R5(F(1, 10), F(1, 50)), R5(F(1, 10)), R5(F(1, 10), F(-1, 50)), R5(F(3, 20), F(-1, 100))]
F10 = half + half[::-1]
assert sum(E10) == 1 and sum(F10) == 1 and all(p.nonnegative() for p in E10 + F10)
assert times(E10, F10) == [F(c, 100) for c in power([1] * 10, 2)]
must_fail(times(E10, E10) == [F(c, 100) for c in power([1] * 10, 2)])
print("   ten sides: the two dice of the README, exact with sqrt(5)")

# ---------- 2. all possible dice with at most 12 sides ----------
print("2. sides, possible loaded dice, with all probabilities > 0, numbers of loaded dice (up to 5) that work, the same with all > 0")
FIELD = {k: Field(k) for k in range(3, 41)}


def works(vectors, r, n):
    """are there r of the vectors (repetition allowed) with the sum (r, ..., r)?"""
    V = set(vectors)
    for c in multisets(sorted(V), r - 1):
        rest = tuple(r - sum(col) for col in zip(*c))
        if rest in V:
            return True
    return False


for k in range(3, 13):
    K = FIELD[k]
    n, fair = K.n, (1,) * K.n
    signs = {m: K.smallest_sign(m) for m in product(range(n + 1), repeat=n) if sum(m) == n}
    assert signs[fair] == 1
    loaded = [m for m, e in signs.items() if e >= 0 and m != fair]
    positive = [m for m in loaded if signs[m] > 0]
    assert all(m[0] <= 1 for m in loaded)                                      # Lemma 3
    first = lambda m: next(i for i in range(n) if m[i] != 1)
    up = [m for m in loaded if m[first(m)] > 1]                                # the first changed exponent is larger than 1
    up_positive = [m for m in up if signs[m] > 0]
    if k == 12:
        assert up_positive == [(1, 1, 1, 2, 0)]
        assert [m for m in positive if m[:3] == (1, 1, 1)] == [(1, 1, 1, 0, 2), (1, 1, 1, 2, 0)]
    else:
        assert up == ([(1, 1, 2, 0)] if k == 10 else []) and not up_positive
    if k == 10:
        assert [m for m in loaded if m[:2] == (1, 1)] == [(1, 1, 0, 2), (1, 1, 2, 0)]
    ok = [r for r in range(1, 6) if works(loaded, r, n)]
    ok_positive = [r for r in range(1, 6) if works(positive, r, n)]
    print("  ", k, len(loaded), len(positive), ok, ok_positive)
    assert ok == ([2, 3, 4, 5] if k == 12 else [2, 4] if k == 10 else [])
    assert ok_positive == ([2, 4] if k == 12 else [])
K = FIELD[11]
must_fail(K.smallest_sign((1, 1, 1, 2, 0)) >= 0)
must_fail(K.smallest_sign((1, 2, 0, 0, 2)) >= 0)

# ---------- 3. the numbers in the proof that small dice do not exist ----------
print("3. the negative coefficients used in Section 4 of PROOF.md")
LIST = [(7, (1, 2, 0), 1), (8, (1, 2, 0), 1),
        (9, (1, 2, 0, 1), 1), (9, (1, 2, 1, 0), 1), (9, (1, 3, 0, 0), 1), (9, (1, 1, 2, 0), 3),
        (10, (1, 2, 0, 1), 1), (10, (1, 2, 1, 0), 1), (10, (1, 3, 0, 0), 1),
        (11, (1, 2, 2, 0, 0), 1), (11, (1, 2, 0, 2, 0), 1), (11, (1, 2, 0, 0, 2), 2), (11, (1, 2, 1, 1, 0), 1),
        (11, (1, 2, 1, 0, 1), 1), (11, (1, 2, 0, 1, 1), 1), (11, (1, 3, 1, 0, 0), 1), (11, (1, 3, 0, 1, 0), 1),
        (11, (1, 3, 0, 0, 1), 1), (11, (1, 4, 0, 0, 0), 1),
        (11, (1, 1, 2, 1, 0), 1), (11, (1, 1, 2, 0, 1), 1), (11, (1, 1, 3, 0, 0), 1), (11, (1, 1, 1, 2, 0), 3)]
for k in (7, 8, 9, 10, 11):                                                    # the list is complete
    n = FIELD[k].n
    need = {m for m in product(range(n + 1), repeat=n) if sum(m) == n and m[0] == 1 and m != (1,) * n
            and m[next(i for i in range(n) if m[i] != 1)] > 1} - ({(1, 1, 2, 0)} if k == 10 else set())
    assert need == {m for q, m, _ in LIST if q == k}
for k, m, c in LIST:
    a = FIELD[k].die(m)[c]
    assert FIELD[k].sign(a) < 0
    print(f"   {k}: {m} coefficient of x^{c} = {float(FIELD[k].value(a)):.4f}")
need = [m for m in product(range(6), repeat=5) if sum(m) == 5 and m[0] == 1 and (m[1] > 1 or m[1] == 1 and m[2] > 1)]
for m in need:                                                                 # twelve sides, Section 5
    K = FIELD[12]
    assert K.sign(K.die(m)[2 if m == (1, 2, 0, 0, 2) else 1]) <= 0
print("   12: all", len(need), "dice of Section 5 have a probability <= 0")

# ---------- 4. the dice of the general construction ----------
print("4. twelve and more sides: the dice of Section 3, exact for 12 to 40 sides; smallest probability times k")
for k in range(12, 41):
    K = FIELD[k]
    s34, s43, s45, s54, s53 = (K.swap(*p) for p in ((3, 4), (4, 3), (4, 5), (5, 4), (5, 3)))
    assert [sum(t) for t in zip(s34, s43)] == [2] * K.n and [sum(t) for t in zip(s34, s45, s53)] == [3] * K.n
    got = [K.smallest_sign(m) for m in (s34, s43, s45, s54, s53)]
    assert got == [0 if k == 12 else 1, 1, 1, 1, 1]
    if k in (12, 13, 14, 16, 20, 30, 40):
        low = []
        for m in (s34, s43, s45, s53):
            w = [K.value(a) for a in K.die(m)]
            low.append(f"{float(k * min(w) / sum(w)):.4f}")
        print("  ", k, *low)
must_fail(FIELD[12].smallest_sign(FIELD[12].swap(3, 5)) >= 0)

# ---------- 5. the test of Lemma 1: cos^2(i pi/k) <= cos(j pi/k) for i < j ----------
DOUBLE, yes, more = {}, 0, 0
for k in range(5, 31):
    K = FIELD[k]
    for i in range(1, K.n + 1):
        for j in range(1, K.n + 1):
            if i == j:
                continue
            ok = K.smallest_sign(K.swap(i, j)) >= 0
            if i > j:
                assert ok and K.smallest_sign(K.swap(i, j)) == 1
                continue
            # 1 + cos(2 i pi/k) <= 2 cos(j pi/k), in 2k-th roots of unity
            K2 = DOUBLE.setdefault(k, None) or Field(2 * k)
            DOUBLE[k] = K2
            a = [0] * (2 * k)
            a[j] += 1
            a[-j] += 1
            a[0] -= 1
            half_sum = [2 * x for x in a]
            half_sum[2 * i] -= 1
            half_sum[-2 * i] -= 1
            test = K2.sign(half_sum) >= 0
            assert ok or not test
            yes += test
            more += ok and not test
print(f"5. 5 to 30 sides: swaps with i > j always work; with i < j the test finds {yes}, and {more} more swaps work without it")
print(f"6. {planted} planted errors are caught")
print("ALL TESTS PASS")
