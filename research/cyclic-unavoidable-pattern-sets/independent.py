"""Check width four without the selector test or the branching algorithm."""
from itertools import permutations, combinations
from pathlib import Path


def rank(w):
    return tuple(1 + sum(a < b for a in w) for b in w)


patterns = list(permutations(range(1, 5)))
bit = {w: 1 << i for i, w in enumerate(patterns)}


def window(w):
    return bit[rank(w)]


def circles(n):
    for rest in permutations(range(2, n+1)):
        p = (1,) + rest
        mask = 0
        for i in range(n):
            mask |= window(tuple(p[(i+j) % n] for j in range(4)))
        yield mask


# Inspect all six-element subsets, without assuming transversality.
pool = [sum(t) for t in combinations(bit.values(), 6)]
for n in (4, 5):
    for c in circles(n):
        pool = [m for m in pool if c & m]
    print('through', n, len(pool))

# Six distinct boundary positions, global minimum first.
seeds = {}
closing = {}
out = {}
for tail in permutations(range(2, 7)):
    p = (1,) + tail
    seeds[p] = window(p[:4]) | window(p[1:5]) | window(p[2:])
    closing[p] = window(p[3:]+p[:1]) | window(p[4:]+p[:2]) | window(p[5:]+p[:3])
    out[p] = []
for tail in permutations(range(2, 8)):
    p = (1,) + tail
    out[rank(p[:6])].append((window(p[3:]), rank(p[:3]+p[4:])))


def accepts(m):
    seen = {p for p, used in seeds.items() if not used & m}
    stack = list(seen)
    while stack:
        p = stack.pop()
        if not closing[p] & m:
            return True
        for label, dest in out[p]:
            if not label & m and dest not in seen:
                seen.add(dest)
                stack.append(dest)
    return False


winners = {m for m in pool if not accepts(m)}
print('all lengths', len(winners))
# Decode the other program's list only after the independent count.
reported = set()
for line in Path(__file__).with_name('classes4.txt').read_text().splitlines():
    code, size, _ = line.split()
    f = []
    for t, digit in zip(permutations((2, 3, 4)), code, strict=True):
        p = (1,) + t
        i = int(digit)
        f.append(p[i:]+p[:i])
    group = {sum(bit[tuple(5-a if c else a for a in p[::s])] for p in f)
             for c in (False, True) for s in (-1, 1)}
    assert len(group) == int(size) and group.isdisjoint(reported)
    reported.update(group)
assert winners == reported
print('same labelled sets')
