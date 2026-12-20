"""Independent positive certificate check. No rule tables or generator imports."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def require(cond, why):
    if not cond:
        sys.exit("REJECT " + why)


def verify(directory, n, size, hist):
    names = '123456789'[:n]
    data = (directory / f'orders{n}.txt').read_text(encoding='ascii').splitlines()
    require(len(data) == size and len(set(data)) == size, f'{n} row count or duplicate')
    require(all(''.join(sorted(w)) == names for w in data), f'{n} invalid ranking')
    # Each of the two cyclic orbits of three rankings must be missing a word.
    for x, y, z in combinations(names, 3):
        local = {''.join(sorted((x, y, z), key=w.index)) for w in data}
        for a, b in [(y, z), (z, y)]:
            require(not {x+a+b, a+b+x, b+x+a} <= local, f'{n} cycle on {x+a+b}')
    counts = Counter()
    for subset in combinations(names, 6):
        # Tuple of positions relative to each other, one coordinate per label.
        projected = set()
        for w in data:
            pos = [w.index(x) for x in subset]
            ranks = sorted(pos)
            projected.add(tuple(ranks.index(i) for i in pos))
        counts[len(projected)] += 1
    require(dict(counts) == hist, f'{n} wrong projection histogram {counts}')
    print(f'{n} points, {size} rankings, min {min(counts)}, histogram {dict(sorted(counts.items()))}')


if __name__ == '__main__':
    path = Path(sys.argv[1])
    verify(path, 6, 45, {45: 1})
    verify(path, 7, 96, {42: 4, 44: 3})
    verify(path, 8, 211, {41: 12, 42: 16})
    verify(path, 9, 486, {39: 12, 40: 6, 41: 9, 42: 38, 43: 14, 44: 4, 45: 1})
    print('PASS lower bounds')
