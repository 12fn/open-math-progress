#!/usr/bin/env python3
"""Standalone verifier. Only standard Python, no files needed except certificates."""
import sys
from functools import cache
from pathlib import Path


def partitions(n):
    # Add the next possible part size, with every possible multiplicity.
    table = [[] for _ in range(n + 1)]
    table[0].append(())
    for size in range(1, n + 1):
        for weight in range(size, n + 1):
            table[weight].extend((size,) + t for t in table[weight - size])
    return sorted((t for t in table[n] if t != (1,) * n), reverse=True)


@cache
def fits(items, bins):
    # Items contain just the nonsingletons. The remaining places take ones.
    if not items:
        return True
    x = items[0]
    for i, b in enumerate(bins):
        if b < x:
            break
        if i and bins[i - 1] == b:
            continue
        new = bins[:i] + (b - x,) + bins[i + 1:]
        if fits(items[1:], tuple(sorted(new, reverse=True))):
            return True
    return False


def order(n):
    rows = partitions(n)
    big = [tuple(x for x in t if x > 1) for t in rows]
    return [{j for j, bins in enumerate(rows)
             if big[j][-1] >= items[-1] and fits(items, bins)}
            for items in big]


def counter(down, rows):
    # Choose one static priority order for eliminating vertices. Independent
    # of the certificate. Put high-priority positions at low bits.
    ids = set(range(len(down)))
    up = [{i for i in ids if j in down[i]} for j in range(len(down))]
    perm = []
    while ids:
        x = max(ids, key=lambda i: (rows[i].count(1),
                                     len((down[i] | up[i]) & ids), -i))
        perm.append(x)
        ids.remove(x)
    bit = {x: 1 << j for j, x in enumerate(perm)}
    lo = [sum(bit[y] for y in down[x]) for x in perm]
    hi = [sum(bit[y] for y in up[x]) for x in perm]
    near = [(l | h) ^ (1 << j) for j, (l, h) in enumerate(zip(lo, hi))]

    # Eight-bit table lookup for the union of open neighborhoods.
    tables = []
    for start in range(0, len(near), 8):
        row = [0]
        for neighbors in near[start:start + 8]:
            row += [z | neighbors for z in row]
        tables.append(row)

    def normalize(s):
        # Return the mask of nonisolates and the number of isolates.
        neighbors = 0
        t = s
        j = 0
        while t:
            neighbors |= tables[j][t & 255]
            t >>= 8
            j += 1
        active = s & neighbors
        return active, (s ^ active).bit_count()

    @cache
    def ideals(s):
        if not s:
            return 1
        v = (s & -s).bit_length() - 1
        # Include v (force all lower vertices), or omit v (exclude all higher).
        a, r = normalize(s & ~lo[v])
        b, t = normalize(s & ~hi[v])
        return (ideals(a) << r) + (ideals(b) << t)

    def count(subset):
        s, r = normalize(sum(bit[i] for i in subset))
        return ideals(s) << r

    return count, ideals.cache_clear


def check(n, path):
    if not 1 <= n <= 16:
        raise ValueError("bad order")
    lines = iter(Path(path).read_text(encoding='ascii').splitlines())

    def record(tag):
        row = next(lines, '').split()
        if not row or row[0] != tag:
            raise ValueError('expected ' + tag)
        return [int(x) for x in row[1:]]

    down = order(n)
    m = len(down)
    if record('order') != [n, m]:
        raise ValueError("header")
    for i, d in enumerate(down):
        if record('down') != [i, *sorted(d)]:
            raise ValueError(f"order relation at {i}")

    left = set(range(m))
    parts = []
    for _ in range(m):
        x, claimed = record('first')
        if x not in left:
            raise ValueError("first-member list")
        left.remove(x)
        rest = {y for y in left if x not in down[y] and y not in down[x]}
        parts.append((x, rest, claimed))
    total, = record('total')
    if next(lines, None) is not None:
        raise ValueError("trailing data")
    if total != 1 + sum(c for _, _, c in parts):
        raise ValueError("sum including empty antichain")

    count, clear = counter(down, partitions(n))
    for x, rest, claimed in parts:
        if count(rest) != claimed:
            raise ValueError(f"first-member count at {x}")
    # Also recompute on the entire poset, ignoring the proposed split.
    if count(range(m)) != total:
        raise ValueError("total")
    clear()
    print(f"k={n} vertices={m} count={total} verified", flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 3:
        check(int(sys.argv[1]), sys.argv[2])
    elif len(sys.argv) == 1:
        for k in range(1, 17):
            check(k, f'cert/{k}.txt')
    else:
        sys.exit("usage: python3 check.py [k file]")
