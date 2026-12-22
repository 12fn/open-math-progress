"""Tests using row DP for pawns, plus a bishop-aware two-column transfer."""
from collections import defaultdict
from itertools import product
from count import counts
from brute import attacks

TABLE = [
    [1]*7,
    [121, 32, 900, 128, 12100, 512, 184900],
    [36, 16, 144, 64, 1024, 256, 6400],
    [1, 65, 1, 1, 1, 1, 1],
    [900, 256, 14161, 4096, 546121, 65536, 18688329],
    [81, 1056, 400, 128, 3136, 512, 20736],
    [1, 4225, 1, 1, 1, 1, 1],
]


def row_test(n, height):
    # Whole rows. Once the next mask is known the current pawns can be
    # labelled. Keep the best size and multiplicity per (current, forced up
    # neighbour present) state. No strip assumptions.
    def near(x):
        return (x << 1) | (x >> 1)
    dp = {(0, 0): (0, 1)}
    for m in range(1, height+1):
        nxt = {}
        for (row, blocked), (size, ways) in dp.items():
            free = ((1 << n)-1) & ~near(blocked)
            below = free
            while True:
                new = row & ~(blocked | near(below))
                w = ways << new.bit_count()
                k = size + below.bit_count()
                state = below, below & near(row)
                best, total = nxt.get(state, (-1, 0))
                if k >= best:
                    nxt[state] = k, w + (total if k == best else 0)
                if not below:
                    break
                below = (below-1) & free
        dp = nxt
        cap = max(s for s, _ in dp.values())
        plain = sum(w << (row & ~blocked).bit_count()
                    for (row, blocked), (s, w) in dp.items() if s == cap)
        c, allways, other = counts(m, n)
        assert (cap, plain) == (c, allways-other), (m, n, cap, plain, c, allways-other)


def strip_test(m, pairs):
    # One parity of tight pairs. Generate all locally legal W,B,bishop
    # strips without using the classification. Track rays of all occupied
    # sites (to exclude new bishops) and of bishops (to exclude new sites).
    raw = attacks(m, 2)
    squares = [2*i+i%2 for i in range(m)]
    strips = []
    for bits in range(1 << m):
        if bits.bit_count() != (2*m+2)//3:
            continue
        occ = [s for i, s in enumerate(squares) if bits >> i & 1]
        mask = sum(1 << s for s in occ)
        options = [[k for k in range(3) if not mask & raw[s][k]] for s in occ]
        for labels in product(*options):
            cols = []
            for j in (0, 1):
                w, b, d = [sum(1 << (s//2) for s, p in zip(occ, labels)
                               if s%2 == j and p == k) for k in range(3)]
                cols.append((w|b|d, (w >> 1) | (b << 1), d))
            strips.append(cols)
    limit = (1 << m)-1
    dp = {(0,)*6: 1}
    for b in range(1, pairs+1):
        nxt = defaultdict(int)
        for state, ways in dp.items():
            for strip in strips:
                last, forbidden, up, down, du, dd = state
                for sites, targets, bishops in strip:
                    if sites & (forbidden|du|dd) or targets & last or bishops & (up|down):
                        break
                    last, forbidden = sites, targets
                    up, down = (up|sites) >> 1, ((down|sites) << 1) & limit
                    du, dd = (du|bishops) >> 1, ((dd|bishops) << 1) & limit
                else:
                    nxt[last, forbidden, up, down, du, dd] += ways
        dp = nxt
        assert sum(dp.values())**2 == counts(m, 2*b)[1], (m, 2*b)


if __name__ == '__main__':
    assert TABLE == [[counts(m, n)[1] for n in range(2, 9)] for m in range(2, 9)]
    print('Chatham Table 1: all 49 entries passed.', flush=True)
    for n in range(1, 9):
        row_test(n, 30)
    print('Pawn row DP: heights 1..30, widths 1..8 passed.', flush=True)
    for m in range(2, 16):
        strip_test(m, 7)
    print('Bishop ray DP: heights 2..15, even widths 2..14 passed.')
