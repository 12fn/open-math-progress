#!/usr/bin/env python3
"""Generate boundary examples without using any enumerated representatives."""
import subprocess
from pathlib import Path
from checker import ABC, normalize, recount, require, systems, check_file, LIMIT


def folded(n, change=None):
    result = []
    for i in range(n):
        a, b = [], []
        for offset in range(1, n):
            j = (i + offset) % n
            first = (i+j) % n < n//2
            if change is not None and {i, j} == set(change):
                first = not first
            (a if first else b).append(ABC[j])
        result.append(''.join(a + b[::-1]))
    return tuple(result)


def delete(rows, v):
    names = ABC[:len(rows)]
    trans = str.maketrans(names.replace(v, ''), names[:-1])
    smaller = tuple(s.replace(v, '').translate(trans) for i, s in zip(names, rows) if i != v)
    return normalize(smaller)


def save(path, collection):
    Path(path).write_text(''.join(' '.join(r)+'\n' for r in collection))


def test():
    for n, expected in enumerate((0, 1, 3, 9, 18, 36, 60, 100), 4):
        r = folded(n)
        require(recount(r) == expected, ('base construction', n))
        save(f'data/base{n}.txt', [r])
        if n <= 10:
            require(normalize(r) in set(systems(f'data/n{n}.txt', n)), ('missing base', n))
        print('base', n, expected, 'found' if n <= 10 else 'recount only')
    for n, change in [(6, (0, 2)), (8, (0, 2)), (9, (0, 7)), (10, (0, 2))]:
        r = folded(n, change)
        require(recount(r) == LIMIT[n], ('boundary', n))
        save(f'data/edge{n}.txt', [r])
        require(normalize(r) in set(systems(f'data/n{n}.txt', n)), ('missing plant', n))
        print('change', n, change, 'score', recount(r), 'found')
    # Feed only the two best deletions of an above-cutoff example to the same join.
    r = folded(10, (0, 5))
    save('data/above10.txt', [r])
    require(recount(r) == 64, 'above-bound construction')
    require(normalize(r) not in set(systems('data/n10.txt', 10)), 'accepted over cutoff')
    deletions = [delete(r, v) for v in ABC[:10]]
    weights = list(map(recount, deletions))
    print('above 10 score', recount(r), 'not present at 63, deletion scores', weights, flush=True)
    parents = sorted(set(deletions[i] for i in sorted(range(10), key=weights.__getitem__)[:2]))
    save('data/parents9.txt', parents)
    check_file(9, 'data/parents9.txt', 38)
    subprocess.run(['./search', 'plant', '10', 'data/parents9.txt', 'data/recovered'], check=True)
    check_file(10, 'data/recovered10.txt', 64)
    require(normalize(r) in set(systems('data/recovered10.txt', 10)), 'above-bound plant missing')
    print('above 10 recovered at 64 in isolated test')


if __name__ == '__main__':
    test()
