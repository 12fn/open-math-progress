"""Largest time per block when every block of M customers may use its own order.

Written for the check of the extension. It does not import or copy the
referee's programs. It works with physical departure times only: a customer
leaves station j when its work there is done and station j+1 has been freed.

Usage: python3 changing_orders.py [largest M for the exact search, default 7]
"""
import sys
from fractions import Fraction as F
from itertools import permutations, product


def serve(prev, k):
    """Departure times of the next customer, whose one unit is at station k."""
    row, t, last = [], prev[0], len(prev) - 1
    for j in range(last + 1):
        t = max(t + (j == k), prev[min(j + 1, last)])
        row.append(t)
    return tuple(row)


def normal(row):
    """Shift the row so that its last entry is zero. Return (row, shift)."""
    return tuple(x - row[-1] for x in row), row[-1]


def claimed(M):
    if M == 2:
        return F(3, 2)
    if M == 4:
        return F(11, 4)
    return F(2 * M + 1, 3) if M % 2 else F(2 * M, 3)


def schedule(M):
    """A period of blocks that attains the claimed time. Labels are 1..M."""
    if M == 2:
        return [(1, 2), (2, 1)]
    if M == 4:
        return [(1, 2, 3, 4), (4, 1, 3, 2), (4, 1, 2, 3), (3, 1, 2, 4)]

    def block(chosen):
        rest = [x for x in range(1, M + 1) if x not in chosen]
        out = []
        for i in range(M):
            out.append(chosen[i // 2] if i % 2 == 0 and i // 2 < len(chosen)
                       else rest.pop(0))
        return tuple(out)

    h = (M + 1) // 2 if M % 2 else M // 2 + 1
    low = h if M % 2 else h - 1
    return [tuple(range(1, M + 1)), block(list(range(M, h - 1, -1))),
            block(list(range(low, 0, -1)))]


def replay(M, blocks):
    """Exact long-run time per block, from a repeated normalized row."""
    row, clock, seen, periods = (0,) * M, 0, {}, 0
    while row not in seen:
        seen[row] = clock, periods
        for b in blocks:
            assert sorted(b) == list(range(1, M + 1))
            for s in b:
                row, d = normal(serve(row, s - 1))
                clock += d
        periods += 1
    c, n = seen[row]
    return F(clock - c, (periods - n) * len(blocks))


def block_edges(M):
    """For each start row, the longest time of one block to each end row."""
    edges = {}
    for bits in product((0, 1), repeat=M - 1):
        row = [0]
        for b in reversed(bits):
            row.append(row[-1] - b)
        start = tuple(reversed(row))
        layer = {0: {start: 0}}
        for _ in range(M):
            new = {}
            for used, rows in layer.items():
                for k in range(M):
                    if used >> k & 1:
                        continue
                    box = new.setdefault(used | 1 << k, {})
                    for r, t in rows.items():
                        r2, d = normal(serve(r, k))
                        if box.get(r2, -1) < t + d:
                            box[r2] = t + d
            layer = new
        edges[start] = layer[(1 << M) - 1]
    return edges


def certify(M, tau):
    """Find integers h with h(end) >= h(start) + q*time - p on every edge,
    tau = p/q. Summing along any block sequence bounds the time per block."""
    p, q = tau.numerator, tau.denominator
    edges = block_edges(M)
    h = dict.fromkeys(edges, 0)
    for _ in range(len(h) + 1):
        changed = False
        for u, out in edges.items():
            for v, w in out.items():
                if h[v] < h[u] + q * w - p:
                    h[v], changed = h[u] + q * w - p, True
        if not changed:
            break
    ok = all(h[v] >= h[u] + q * w - p for u, o in edges.items() for v, w in o.items())
    return ok, len(h), sum(map(len, edges.values()))


def literal(M, K):
    """Every sequence of K blocks from an empty line. Largest departure time."""
    rows = {(0,) * M}
    for _ in range(K):
        new = set()
        for r in rows:
            for order in permutations(range(M)):
                x = r
                for k in order:
                    x = serve(x, k)
                new.add(x)
        rows = new
    return max(r[-1] for r in rows)


def main():
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    print("Direct enumeration of all block sequences, largest time after K blocks")
    for M, K, want in ((2, 8, [2, 3, 5, 6, 8, 9, 11, 12]),
                       (3, 6, [3, 5, 7, 10, 12, 14]), (4, 4, [4, 6, 9, 12])):
        got = [literal(M, k) for k in range(1, K + 1)]
        assert got == want
        assert all(t <= k * claimed(M) + M for k, t in enumerate(got, 1))
        print("  M =", M, got)
    for M in range(2, 31):
        assert replay(M, schedule(M)) == claimed(M), M
        assert claimed(M) > (M + 1) // 2
    print("Schedules attaining the claimed time replayed for M = 2 to 30")
    assert replay(2, [(1, 2)]) == 1
    for M in range(2, top + 1):
        ok, n, e = certify(M, claimed(M))
        assert ok, M
        # the same search must reject a slightly smaller value
        assert not certify(M, claimed(M) - F(1, 100))[0]
        print(f"  M = {M}: no block sequence exceeds {claimed(M)} per block, "
              f"least throughput {M / claimed(M)} ({n} rows, {e} edges)", flush=True)
    print("CHANGING ORDERS OK")


main()
