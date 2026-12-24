"""The examples of the paper, by listing all sets and searching the components. Exact integers.
integrity(G) = min over S of |S| + (largest component of G - S), so every kept family gives an upper bound."""
from itertools import combinations
from math import comb


def sets(n, k):
    return [sum(1 << (i - 1) for i in c) for c in combinations(range(1, n + 1), k)]


def components(family):
    left, sizes = set(family), []
    while left:
        stack, size = [left.pop()], 1
        while stack:
            v = stack.pop()
            new = [w for w in left if not v & w]
            left.difference_update(new)
            size += len(new)
            stack += new
        sizes.append(size)
    return sorted(sizes, reverse=True)


def value(n, k, family):
    c = components(family)
    return comb(n, k) - len(family) + c[0], c


def at_least(n, k, t, m):
    first = (1 << m) - 1
    return [v for v in sets(n, k) if (v & first).bit_count() >= t]


def conjecture(n, k):
    return comb(n, k) - comb(n - 1, k - 1) + 1


for n, k in [(10, 4), (12, 5), (14, 6), (15, 6), (11, 4), (13, 5)]:
    assert len(set(sets(n, k))) == comb(n, k)
    v, c = value(n, k, [x for x in sets(n, k) if x & 1])
    assert v == conjecture(n, k) and c[0] == 1          # the star gives the conjectured value
    for t in (3, 2):
        F = at_least(n, k, t, 2 * t)
        v, c = value(n, k, F)
        assert c[0] == 2 * comb(n - 2 * t, k - t)
        print(f"K({n},{k}), at least {t} of {2*t}: kept {len(F)}, deleted {comb(n, k) - len(F)}, "
              f"largest component {c[0]}, integrity <= {v}, conjecture {conjecture(n, k)}"
              + ("  COUNTEREXAMPLE" if v < conjecture(n, k) else ""))

F = at_least(10, 4, 3, 6)
c = value(10, 4, F)[1]
print("K(10,4), at least 3 of 6: component sizes", {s: c.count(s) for s in sorted(set(c))})

F = at_least(9, 4, 3, 6)
v, c = value(9, 4, F)
print(f"K(9,4), at least 3 of 6: kept {len(F)}, integrity <= {v}")
extra = sum(1 << (i - 1) for i in (1, 7, 8, 9))
assert extra not in F
v, c = value(9, 4, F + [extra])
print(f"K(9,4), the same with {{1,7,8,9}}: kept {len(F) + 1}, component sizes",
      {s: c.count(s) for s in sorted(set(c))}, f"integrity <= {v}")

# Lower bound for K(10,4), Proposition 6: |F| <= 84(1 + a/10), a <= min(c/2, 6 + 9c/210), integrity >= min (210 - |F| + c)
from fractions import Fraction as Q
low = min(210 - 84 * (1 + min(Q(c, 2), 6 + Q(9 * c, 210)) / 10) + c for c in range(1, 211))
print("K(10,4), lower bound", low, "so integrity >=", -(-low.numerator // low.denominator))
