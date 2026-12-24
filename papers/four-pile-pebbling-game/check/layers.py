"""Losing positions of the game on n piles, layer by layer.

A move takes k+1 pebbles from one pile and puts k on another. Positions are written with the piles in decreasing order.
"""


def partitions(m, n, cap):
    """All (x_1 >= ... >= x_n >= 0) with sum m and x_1 <= cap."""
    if n == 1:
        if m <= cap:
            yield (m,)
        return
    for a in range((m + n - 1) // n, min(m, cap) + 1):
        for tail in partitions(m - a, n - 1, a):
            yield (a,) + tail


def layers(k, n, limit):
    """Yield (m, set of losing positions of total m) for m = 0, ..., limit. Moves are undone from losing positions."""
    winning = set()
    for m in range(limit + 1):
        losing = set(partitions(m, n, m)) - winning
        yield m, losing
        winning = set()
        for p in losing:
            for j in range(n):
                if p[j] < k:
                    break
                for i in range(n):
                    if i != j:
                        x = list(p)
                        x[i] += k + 1
                        x[j] -= k
                        winning.add(tuple(sorted(x, reverse=True)))


def paired(x):
    a, b, c, d = sorted(x)
    return a == b and c == d


def need(ok, text):
    """Stop with an error if a check fails. Not switched off by python -O."""
    if not ok:
        raise SystemExit("CHECK FAILED: " + text)
