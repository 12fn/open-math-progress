"""The general bound of Section 2 against exact game values: random graphs, disjoint stars, and one graph that explains
why the board program lets Dominator play every move. Standard library only, exact fractions."""
import itertools
import math
import random
from fractions import Fraction as F
from functools import lru_cache


def game(masks):
    """Exact numbers of moves (Dominator starts, Staller starts), every legal move allowed."""
    full = (1 << len(masks)) - 1

    @lru_cache(None)
    def value(done, dominator):
        if done == full:
            return 0
        after = [1 + value(done | m, not dominator) for m in masks if m & ~done]
        return min(after) if dominator else max(after)
    return value(0, True), value(0, False)


def closed(n, edges):
    masks = [1 << v for v in range(n)]
    for u, v in edges:
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    return masks


def smallest_dominating_set(masks):
    full = (1 << len(masks)) - 1
    for size in range(1, len(masks) + 1):
        for c in itertools.combinations(range(len(masks)), size):
            union = 0
            for v in c:
                union |= masks[v]
            if union == full:
                return list(c)


# 1. Random graphs, random partitions
random.seed(2026)
graphs, equal_d, equal_s, extremal = 1200, 0, 0, 0
for _ in range(graphs):
    n = random.randint(4, 10)
    p = random.choice((0.05, 0.1, 0.15, 0.25, 0.4))
    N = closed(n, [e for e in itertools.combinations(range(n), 2) if random.random() < p])
    centres = smallest_dominating_set(N)
    gamma = len(centres)
    if random.random() < 0.3 and gamma < n:                 # not only smallest sets
        centres.append(random.choice([v for v in range(n) if v not in centres]))
    part = [0] * len(centres)
    for v in range(n):
        part[random.choice([i for i, c in enumerate(centres) if N[c] >> v & 1])] += 1
    K, sigma = len(centres), sum(F(1, 2**s) for s in part)
    d, s = game(N)
    assert d <= math.floor(2 * K - 2 * sigma) and s <= math.ceil(2 * K - 2 * sigma), (N, centres, part)
    equal_d += d == math.floor(2 * K - 2 * sigma)
    equal_s += s == math.ceil(2 * K - 2 * sigma)
    if d == 2 * gamma - 1:
        extremal += 1
        assert 2 ** (n - gamma) >= gamma**gamma             # n >= gamma (1 + log2 gamma)
print(f"{graphs} random graphs with 4 to 10 vertices: the bound holds, with equality {equal_d} times (Dominator starts) and {equal_s} times (Staller starts)")
print(f"gamma_g = 2 gamma - 1 for {extremal} of them, and all have at least gamma (1 + log2 gamma) vertices")


# 2. K disjoint stars with q leaves. A state lists the numbers of undominated leaves of the unfinished stars.
@lru_cache(None)
def stars(state, dominator):
    if not state:
        return 0
    after = []
    for i, u in enumerate(state):
        if i and u == state[i - 1]:
            continue
        rest = state[:i] + state[i + 1:]
        after.append(1 + stars(rest, not dominator))        # the centre
        if u > 1:
            after.append(1 + stars(tuple(sorted(rest + (u - 1,))), not dominator))  # a leaf
    return min(after) if dominator else max(after)


for q, top in ((1, 14), (2, 14), (3, 14), (4, 14), (5, 12)):
    general = 0
    for K in range(1, top + 1):
        x = 2 * K * (1 - F(1, 2**q))
        d, s = stars((q,) * K, True), stars((q,) * K, False)
        assert (d, s) == (math.floor(x), math.ceil(x)), (q, K)
        assert (d == 2 * K - 1) == (K <= 2 ** (q - 1))
        general += d == math.floor(2 * K * (1 - F(1, 2 ** (q + 1))))
    print(f"stars with {q} leaves, K = 1..{top}: values floor(2K(1-2^-{q})) and ceil(2K(1-2^-{q})); the general form with 2^-{q + 1} is attained for {general} of {top}")

# 3. Three stars with 3 leaves, and a vertex 12 joined to the centre and to two leaves of each star.
# Dominator needs a move that does not lower the covering number.
edges = [(4 * i, 4 * i + j) for i in range(3) for j in (1, 2, 3)] + [(12, 4 * i + j) for i in range(3) for j in (0, 1, 2)]
N = closed(13, edges)
full = (1 << 13) - 1


@lru_cache(None)
def tau(done):
    if done == full:
        return 0
    v = next(v for v in range(13) if not done >> v & 1)
    return 1 + min(tau(done | m) for m in N if m >> v & 1)


@lru_cache(None)
def lowering(done, dominator):
    if done == full:
        return 0
    after = [1 + lowering(done | m, not dominator) for m in N if m & ~done and (not dominator or tau(done | m) < tau(done))]
    return min(after) if dominator else max(after)


print(f"example with 13 vertices: gamma = {tau(0)}, gamma_g = {game(N)[0]}, but {lowering(0, True)} if Dominator must lower the covering number with every move")
assert (tau(0), game(N)[0], lowering(0, True)) == (3, 4, 5)
