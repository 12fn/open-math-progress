"""Part (ii): the reduction for the program as printed.  Exact integers, three bins.   python3 cycles.py"""
import itertools
import sys

if len(sys.argv) != 1:
    print("usage: python3 cycles.py", file=sys.stderr)
    sys.exit(64)
N = 3


def splits(x, b):
    return any(all(sum(v for v, k in zip(x, c) if k == j) == b for j in range(N)) for c in itertools.product(range(N), repeat=len(x)))


def nobody_late_all_choices(x):                 # every way to fill the precedence variables
    S, b = sum(x), sum(x) // N
    M = S + 1
    p = list(x) + [M] * N
    d = [(N - 1) * M + S] * len(x) + [M + M * (N - 1) // 2 + b] * N
    assert max(d) <= sum(p)
    m = len(p)
    pairs = list(itertools.combinations(range(m), 2))
    for c in range(1 << len(pairs)):
        done = p[:]
        for t, (i, j) in enumerate(pairs):
            if c >> t & 1:
                done[j] += p[i]
            else:
                done[i] += p[j]
        if all(u <= v for u, v in zip(done, d)):
            return True
    return False


def nobody_late(x):                             # the order among the elements does not matter: checked at both extremes
    S, b = sum(x), sum(x) // N
    M = S + 1
    d_el, d_bin = (N - 1) * M + S, M + M * (N - 1) // 2 + b
    sets = []                                   # sets of bins that an element may precede (in the reversed choice)
    for r in range(1 << N):
        bins_before = N - bin(r).count("1")
        ok = [bins_before * M + x_i <= d_el for x_i in x] + [bins_before * M + S <= d_el]
        assert len(set(ok)) == 1
        if ok[0]:
            sets.append(r)
    for t in range(8):                          # tournaments on three bins
        wins = [(0, 1), (0, 2), (1, 2)]
        load = [M] * N
        for k, (i, j) in enumerate(wins):
            load[j if t >> k & 1 else i] += M
        for c in itertools.product(sets, repeat=len(x)):
            if all(load[j] + sum(v for v, r in zip(x, c) if r >> j & 1) <= d_bin for j in range(N)):
                return True
    return False


full = {True: 0, False: 0}
for x in itertools.combinations_with_replacement(range(1, 6), 3):
    if sum(x) % N == 0:
        y = splits(x, sum(x) // N)
        assert nobody_late_all_choices(x) == y == nobody_late(x), x
        full[y] += 1
short = {True: 0, False: 0}
for m in (4, 5):
    for x in itertools.combinations_with_replacement(range(1, 5), m):
        if sum(x) % N == 0:
            y = splits(x, sum(x) // N)
            assert nobody_late(x) == y, x
            short[y] += 1
print(f"part (ii), all 2^15 choices: {full[True]} instances with a partition, {full[False]} without, all correct")
print(f"part (ii), four and five elements: {short[True]} with, {short[False]} without, all correct")
assert full == {True: 5, False: 8}, full
assert short == {True: 11, False: 18}, short
