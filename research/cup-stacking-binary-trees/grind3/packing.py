"""Construct and verify a complete packing, grouping identical receivers.

This cross-check does not assume the aggregate capacity inequalities.
Only the four counts in each output row, its multiplicity and the original
demand are needed to certify the packing.
"""
from collections import Counter


def chunks(copies, limit, available):
    """Give at most limit items per copy, greedily, in at most three runs."""
    if limit:
        full, partial = divmod(min(limit * copies, available), limit)
        if full:
            yield full, limit
            copies -= full
        if partial:
            yield 1, partial
            copies -= 1
    if copies:
        yield copies, 0


def allocate(p, supply, requests):
    # Each request gives demand, number of equal bins, packet count per bin.
    start = []
    ones, twos = supply[1:3]
    for d, copies, n in requests:
        h = n * p - d
        x, y = int(h % 3 == 1), int(h % 3 == 2)
        ones -= copies * x
        twos -= copies * y
        capacity = min((h - x - 2*y) // 3, n - x - y - (h - x - 2*y) // 3)
        start.append((d, copies, n, h, x, y, capacity))
    assert min(ones, twos) >= 0
    triples = abs(ones - twos) // 3
    pairs = min(ones, twos)
    for d, copies, n, h, x, y, cap in start:
        for run, a in chunks(copies, cap // 2, triples):
            triples -= run * a
            for repeat, b in chunks(run, cap - 2*a, pairs):
                pairs -= repeat * b
                i = x + b + (3*a if ones > twos else 0)
                j = y + b + (3*a if ones < twos else 0)
                k = (h - i - 2*j) // 3
                yield d, repeat, (n-i-j-k, i, j, k)


def verify(p, supply, demands, witness):
    """Check each bin exactly and use each packet once, independent of allocation."""
    seen = Counter()
    used = [0, 0, 0, 0]
    for demand, multiplicity, row in witness:
        assert type(demand) is int and type(multiplicity) is int
        assert multiplicity > 0 and len(row) == 4
        amount = 0
        for height, count in enumerate(row):
            assert type(count) is int and count >= 0
            amount += count * (p - height)
            used[height] += count * multiplicity
        assert amount == demand
        seen[demand] += multiplicity
    assert all(type(x) is int for x in supply) and all(type(x) is int for x in demands.values())
    assert used == supply and seen == demands
