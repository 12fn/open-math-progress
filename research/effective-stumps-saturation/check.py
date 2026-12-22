"""Verify orders independently by evaluating both polarities and pruning."""
from collections import Counter
from itertools import combinations
from math import comb, isqrt
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def actual(m, p, orders):
    full = (1 << m)-1
    errors = set()
    for order in orders:
        assert sorted(order) == list(range(m))
        # Start predicting negative everywhere and switch the prefix to positive.
        mistake = (1 << p)-1
        for i, point in enumerate(order[:-1]):
            mistake ^= 1 << point
            if (point < p) != (order[i+1] < p):
                errors.add(mistake)
                errors.add(full ^ mistake)
    levels = sorted(set(map(int.bit_count, errors)))

    def survives(a):
        size = a.bit_count()
        if size == levels[0]:
            return True
        ones = [1 << i for i in range(m) if a & (1 << i)]
        for j in reversed(levels):
            if j < size:
                for drop in combinations(ones, size-j):
                    if (a - sum(drop)) in errors:
                        return False
        return True

    return {a for a in errors if survives(a)}


def radius(k):
    # 1+8k lies between consecutive odd squares, inclusively on the upper end.
    return (isqrt(8*k)+3)//2


def bound(n, d):
    score = min(2*d, n+1)
    for k in range(1, min(d, n-2)+1):
        score = max(score, k+min(2*d-2*k, n-radius(k)))
    return (2*n-2)*d+score


def check_line(line):
    kind, size, *words = line.split()
    n = int(size)
    m = 2*n + int(kind in {"odd", "rank", "mixed"})
    alphabet = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
    orders = [[alphabet.index(c) for c in word] for word in words]
    d = len(orders)
    assert d
    result = actual(m, n, orders)
    if kind in {"odd", "rank"}:
        widths = [comb(n, i)*comb(n+1, n-i) for i in range(n)]
        counts = Counter((a & ((1 << n)-1)).bit_count() for a in result)
        assert all(a.bit_count() == n and a != (1 << n)-1 for a in result)
        assert [counts[i] for i in range(n)] == [min(2*d, w) for w in widths]
        if kind == "odd":
            assert d*2 == max(widths) and len(result) == comb(m, n)-1
        else:
            assert d*2 < max(widths)
    elif kind == "even":
        assert d == max(comb(n, i)*comb(n, i+1) for i in range(n))
        assert len(result) == comb(m, n-1) and all(a.bit_count() == n-1 for a in result)
    elif kind == "sparse":
        assert d == (1 if n in (1, 3) else n-1) and len(result) == (m-1)*d
    else:
        assert kind == "mixed"
        assert len(result) == bound(n, d), (kind, n, d, len(result), bound(n, d))
    return kind, n, d


def run():
    with open("small.json") as src:
        small = json.load(src)
    for m, row in enumerate([[1], [2], [3,4], [4,7,9], [5,9,11,12,13,13,14,14,15]], 2):
        for d, target in enumerate(row, 1):
            q, p, orders = small[str(m)][str(d)]
            assert q == target and 0 < p < m and 0 < len(orders) <= d
            assert len(actual(m, p, orders)) == q
    expected = set()
    for n in range(1, 10):
        expected.add(("odd", n, comb(n, n//2)*comb(n+1, (n+1)//2)//2))
        expected.add(("even", n, comb(n, (n-1)//2)*comb(n, (n+1)//2)))
    for n in range(2, 6):
        for d in range(1, comb(n, n//2)*comb(n+1, (n+1)//2)//2):
            expected.add(("rank", n, d))
    for n in range(1, 20):
        expected.add(("sparse", n, 1 if n in (1, 3) else n-1))
    for n in range(8, 20):
        for d in range(1, 2*n-1-radius(n-2)):
            expected.add(("mixed", n, d))
    total = Counter()
    with open("orders.txt") as src:
        for line in src:
            key = check_line(line)
            expected.remove(key)
            total[key[0]] += 1
    assert not expected
    print("Direct evaluation passed on 16 small cases and", sum(total.values()), "other systems.")
    print(dict(total))


if __name__ == "__main__":
    run()

