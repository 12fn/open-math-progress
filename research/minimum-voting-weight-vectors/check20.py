"""Exact check of the 20-voter game with five types and five minimum-sum representations.

Voters fall into five groups: two individuals, then blocks of 7, 6 and 5 voters. A coalition
matters only through how many members it has from each group, so 2*2*8*7*6 = 1344 count
vectors cover all 2^20 coalitions. Standard library only.
"""
import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def require(test, why):
    if not test:
        raise ValueError(why)


def dot(c, w):
    return sum(x * y for x, y in zip(c, w))


def small_representations(sizes, game, limit):
    """All (quota, weights) with total at most `limit` that represent the game.

    Every nonnegative integer weight vector constant on groups is covered. Nothing about the
    quota, the block weights or the minimum is assumed. A vector represents the game for some
    quota exactly when its lightest winner is heavier than its heaviest loser. All quotas in
    between are listed.
    """
    n = len(sizes)
    win = [c for c, w in game.items() if w and not any(
        c[i] and game[c[:i] + (c[i] - 1,) + c[i + 1:]] for i in range(n))]
    lose = [c for c, w in game.items() if not w and not any(
        c[i] < sizes[i] and not game[c[:i] + (c[i] + 1,) + c[i + 1:]] for i in range(n))]
    block_win = [c[2:] for c in win if c[:2] == (0, 0)]
    block_lose = [c[2:] for c in game if c[:2] == (0, 0) and not game[c]]
    block_lose = [c for c in block_lose if not any(
        c != d and all(x <= y for x, y in zip(c, d)) for d in block_lose)]
    found = []
    triples = survivors = 0
    a, b, c = sizes[2:]
    for x in range(limit // a + 1):
        for y in range((limit - a * x) // b + 1):
            for z in range((limit - a * x - b * y) // c + 1):
                triples += 1
                block = (x, y, z)
                low = min(dot(s, block) for s in block_win)
                if any(dot(s, block) >= low for s in block_lose):
                    continue
                survivors += 1
                rest = limit - dot(sizes[2:], block)
                for u in range(rest + 1):
                    for v in range(rest - u + 1):
                        w = (u, v) + block
                        top = min(dot(s, w) for s in win)
                        bottom = -1
                        for s in lose:
                            bottom = max(bottom, dot(s, w))
                            if bottom >= top:
                                break
                        else:
                            found += [(q, w) for q in range(bottom + 1, top + 1)]
    return found, triples, survivors


def check(data):
    sizes, q, rows = data['sizes'], data['quota'], data['weights']
    require(sizes == [1, 1, 7, 6, 5], 'sizes')
    require(type(q) is int and q == 210, 'quota')
    require(type(rows) is list and len(rows) == 5, 'count')
    for w in rows:
        require(type(w) is list and len(w) == 5 and
                all(type(x) is int and x >= 0 for x in w), 'row')
        require(dot(sizes, w) == 840, 'total')
    require(len(set(map(tuple, rows))) == 5, 'duplicate')

    # 1. The game itself, fixed here and not read from the file.
    ref = (87, 123, 30, 35, 42)
    game = {c: dot(c, ref) >= 210 for c in product(*(range(k + 1) for k in sizes))}
    require(len(game) == 1344, 'coverage')

    # 2. Every listed vector gives the same outcome for every coalition.
    for w in rows:
        for c, winning in game.items():
            if (dot(c, w) >= q) != winning:
                raise ValueError(f'changed outcome {c} in {w}')

    # 3. Exactly five types: a swap that changes the outcome exists for every pair of groups.
    for i, j in combinations(range(5), 2):
        def differs(c):
            d = list(c)
            d[i] -= 1
            d[j] += 1
            return game[c] != game[tuple(d)]
        require(any(c[i] and c[j] < sizes[j] and differs(c) for c in game),
                f'merged types {i},{j}')
    # The four swaps printed in the README, lightest pair first.
    swaps = [((0, 0, 0, 5, 0), 2, 3), ((0, 0, 1, 4, 0), 3, 4),
             ((0, 0, 5, 0, 0), 4, 0), ((0, 0, 3, 0, 0), 0, 1)]
    for c, i, j in swaps:
        def plus(k):
            return game[tuple(x + (h == k) for h, x in enumerate(c))]
        require(all(c[k] < sizes[k] for k in (i, j)) and not plus(i) and plus(j), 'swap table')

    # 4. The inputs to the written lower bound: four disjoint winning groups that use every
    #    voter, and a losing coalition whose share of the block totals is 209/210.
    winners = [(1, 1, 0, 0, 0), (0, 0, 7, 0, 0), (0, 0, 0, 6, 0), (0, 0, 0, 0, 5)]
    require(all(game[c] for c in winners), 'winners')
    require([sum(c) for c in zip(*winners)] == sizes, 'partition')
    require(not game[(0, 0, 3, 1, 2)], 'loser')
    share = Fraction(3, 7) + Fraction(1, 6) + Fraction(2, 5)
    require(share == Fraction(209, 210), 'share')
    # q-1 >= share*q gives q >= 1/(1-share), and the total is at least 4q.
    bound = 4 / (1 - share)
    require(bound == 840, 'bound')

    # 5. Exhaustion: every representation with total at most 840, by brute force.
    found, triples, survivors = small_representations(tuple(sizes), game, 840)
    require({dot(sizes, w) for _, w in found} == {840}, 'smaller total')
    require(all(k == 210 for k, _ in found), 'other quota')
    require(len(found) == 5 and {w for _, w in found} == set(map(tuple, rows)), 'completeness')
    return (f'PASS: 1344 count vectors x 5 rows, 10 type pairs, lower bound 840; '
            f'{triples} block-weight triples tried, {survivors} survive, '
            f'exactly {len(found)} representations with total at most 840')


if __name__ == '__main__':
    print(check(json.loads(Path(__file__).with_name('certificate20.json').read_text())))
