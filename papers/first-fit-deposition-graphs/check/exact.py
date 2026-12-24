"""Exact densities of the first layers, by following all arrival orders of the first few layers with exact fractions.
Compared with: Table I of Fleurke and van Enter (n = 3), Theorem 5 (n = 4, every layer), Theorem 6 (stars), Section 1 (n = 5)."""
from fractions import Fraction as F
from math import comb, factorial


def densities(n, edges, layers):
    "density[r][x]: probability that site x is finally occupied in layer r+1. A car that finds no place in the first layers is ignored."
    block = [1 << x for x in range(n)]
    for a, b in edges:
        block[a] |= 1 << b
        block[b] |= 1 << a
    now, density = {(0,) * layers: F(1)}, [[F(0)] * n for _ in range(layers)]
    while now:
        later = {}
        for state, p in now.items():
            moves = []
            for x in range(n):
                for r in range(layers):
                    if not state[r] & block[x]:
                        moves.append(state[:r] + (state[r] | 1 << x,) + state[r + 1:])
                        break
            for s in moves:
                later[s] = later.get(s, 0) + p / len(moves)
            if not moves:
                for r in range(layers):
                    for x in range(n):
                        if state[r] >> x & 1:
                            density[r][x] += p
        now = later
    return density


path = lambda n: [(i, i + 1) for i in range(n - 1)]
star = lambda m: [(0, i) for i in range(1, m + 1)]

# three sites: the printed table, and the formula in the text after Theorem 6
table = [F(1, 3), F(11, 27), F(35, 81), F(971, 2187), F(8881, 19683)]
three = [row[1] for row in densities(3, path(3), 5)]
tied = lambda r: sum(F(factorial(r + k), factorial(k) ** 2 * factorial(r - k) * 3 ** (r + k + 1)) for k in range(r + 1))
assert three == table == [(1 - tied(r)) / 2 for r in range(5)]
print("n = 3, centre, layers 1 to 5:", *three, "= printed table = formula")

# the formula also gives the other five printed values
more = [F(80811, 177147), F(733209, 1594323), F(6640491, 14348907), F(60067809, 129140163), F(542880971, 1162261467)]
assert more == [(1 - tied(r)) / 2 for r in range(5, 10)]
print("n = 3, layers 6 to 10: printed table = formula")

# four sites
four = densities(4, path(4), 6)
for r in range(1, 7):
    shift = F(comb(2 * r, r), 4 ** (r + 1))
    assert four[r - 1] == [F(1, 2) + shift, F(1, 2) - shift, F(1, 2) - shift, F(1, 2) + shift]
print("n = 4, centre, layers 1 to 6:", *(row[1] for row in four), "= 1/2 - C(2r,r)/4^(r+1)")

# five sites: the densities fall at first
five = densities(5, path(5), 4)
centre = [row[2] for row in five]
assert centre == [F(7, 15), F(7283, 16875), F(178669, 421875), F(1803806401, 4271484375)]
print("n = 5, centre, layers 1 to 4:", *centre, "=", *(f"{float(p):.4f}" for p in centre))
print("n = 5, second site, layers 1 to 4:", *(f"{float(row[1]):.4f}" for row in five))

# stars: 0 <= 1/2 - density(hub, layer r+1) <= m(m-1)/(8 sqrt(e r)). Squared, with e > 2.71 replaced by the larger bound e < 2.72
for m in (2, 3, 4, 5):
    hub = [F(1, 2) - row[0] for row in densities(m + 1, star(m), 4)]
    assert all(gap >= 0 for gap in hub)
    assert all(hub[r] ** 2 * 64 * F(272, 100) * r <= (m * (m - 1)) ** 2 for r in range(1, 4))
    print(f"star with {m} leaves, 1/2 - density of the hub, layers 1 to 4:", *(f"{float(gap):.4f}" for gap in hub), "within the bound")
print("exact: ok")
