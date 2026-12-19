#!/usr/bin/env python3
"""Randomized test of the packing lemma of Section 2, implemented literally
from its proof (reserve P of each of u, u+1 per demand; prefix cuts; swaps).
Also tries adversarial packet orders. Asserts an exact partition each time."""
import random


def pack(packets, demands, P, u):
    n = len(demands)
    pk = list(packets)
    assert all(1 <= p <= P for p in pk) and sum(pk) == sum(demands)
    assert all(d > 2 * P * P for d in demands)
    assert pk.count(u) >= n * P and pk.count(u + 1) >= n * P
    reserved = [[u] * P + [u + 1] * P for _ in range(n)]
    for _ in range(n * P):
        pk.remove(u)
        pk.remove(u + 1)
    rem = [d - P * (2 * u + 1) for d in demands]
    assert all(r > 0 for r in rem)
    # prefix cuts
    bins = [[] for _ in range(n)]
    i = 0
    acc = 0
    S = 0
    for b in range(n):
        S += rem[b]
        while i < len(pk) and acc + pk[i] <= S:
            bins[b].append(pk[i]); acc += pk[i]; i += 1
        assert 0 <= S - acc <= P - 1
    assert i == len(pk) and acc == S
    err = [sum(bins[b]) + sum(reserved[b]) - demands[b] for b in range(n)]
    assert all(abs(e) < P for e in err) and sum(err) == 0
    exc = [b for b in range(n) for _ in range(max(err[b], 0))]
    dfc = [b for b in range(n) for _ in range(max(-err[b], 0))]
    assert len(exc) == len(dfc)
    for a, b in zip(exc, dfc):
        reserved[a].remove(u + 1); reserved[a].append(u)
        reserved[b].remove(u); reserved[b].append(u + 1)
    for b in range(n):
        assert sum(bins[b]) + sum(reserved[b]) == demands[b]
    return [bins[b] + reserved[b] for b in range(n)]


def trial(rng):
    P = rng.randint(2, 9)
    u = rng.randint(1, P - 1)
    n = rng.randint(1, 6)
    demands = [rng.randint(2 * P * P + 1, 2 * P * P + 60) for _ in range(n)]
    total = sum(demands)
    pk = [u] * (n * P) + [u + 1] * (n * P)
    rest = total - sum(pk)
    if rest < 0:
        return False
    while rest > 0:
        x = rng.randint(1, min(P, rest))
        pk.append(x); rest -= x
    order = rng.choice(['shuffle', 'asc', 'desc'])
    if order == 'shuffle':
        rng.shuffle(pk)
    elif order == 'asc':
        pk.sort()
    else:
        pk.sort(reverse=True)
    res = pack(pk, demands, P, u)
    from collections import Counter
    assert Counter(x for b in res for x in b) == Counter(pk)
    return True


if __name__ == '__main__':
    rng = random.Random(7)
    ok = sum(trial(rng) for _ in range(20000))
    print('packing lemma: %d random instances partitioned exactly' % ok)
