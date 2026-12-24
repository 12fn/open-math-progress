"""The families 'at least j of the first 2j points' for all n, k in a range, with the formulas of Section 3. Exact."""
from fractions import Fraction as Q
from math import comb


def gain(n, k, j):
    """|F_j| - c_1 - alpha. The conjecture fails at (n, k) if this is >= 0."""
    size = sum(comb(2 * j, i) * comb(n - 2 * j, k - i) for i in range(j, min(k, 2 * j) + 1))
    return size - 2 * comb(n - 2 * j, k - j) - comb(n - 1, k - 1)


def fails(k, js):
    ns = [n for n in range(2 * k + 2, 8 * k) if any(gain(n, k, j) >= 0 for j in js if j <= k)]
    assert ns == list(range(2 * k + 2, 2 * k + 2 + len(ns)))        # an interval that starts at 2k+2
    return f"{ns[0]}..{ns[-1]}" if ns else "none"


for k in range(2, 201):
    for n in range(2 * k + 2, 4 * k + 3):
        assert gain(n, k, 2) == comb(n - 3, k - 2) - comb(n - 4, k - 1)
        assert (gain(n, k, 2) >= 0) == ((n - 3) * (k - 1) >= (n - k - 1) * (n - k - 2))
print("explicit condition for j = 2: agrees for k = 2..200")
print("k | n with a counterexample, j=2 | j=3 | j=2..6")
for k in list(range(2, 21)) + [50, 100, 200]:
    print(k, "|", fails(k, [2]), "|", fails(k, [3]), "|", fails(k, range(2, 7)))


def limit(p, j):
    return sum(comb(2 * j, i) * p**i * (1 - p)**(2 * j - i) for i in range(j, 2 * j + 1)) - 2 * (p * (1 - p))**j - p


def quartic(p):
    return 8 * p**4 - 22 * p**3 + 17 * p**2 - p - 1


for i in range(12):                                     # more points than the degree, so these are identities
    p = Q(i, 11)
    assert limit(p, 2) == -p * (1 - p) * (p * p - 3 * p + 1)
    assert limit(p, 3) == p * (1 - p) * quartic(p)
print("limit formulas for j = 2, 3: identities")
a, b = Q(37171, 100000), Q(37172, 100000)
assert quartic(a) < 0 < quartic(b)
lo, hi = a, b
for _ in range(40):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if quartic(mid) < 0 else (lo, mid)
assert (1 / lo - 1 / hi) < Q(1, 10**9)
print("zero of the quartic: p = %.7f, 1/p = %.7f" % (lo, 1 / lo))
