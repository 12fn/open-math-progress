"""Offline and independent of both constructors. Python >=3.10, no dependencies."""
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import argparse


def require(test, why):
    if not test:
        raise ValueError(why)


@cache
def traces(m, column):
    # Recover the real coordinate of every point and evaluate every threshold.
    names = '0123456789ab'[:m]
    require(''.join(sorted(column)) == names, f'bad column {column!r}')
    values = [column.index(x) for x in names]
    return frozenset(tuple((v <= theta) == polarity for v in values)
                     for theta in range(-1, m) for polarity in (True, False))


def verify(m, ell, rows):
    require(len(rows) == ell, f'wrong number of features for {m},{ell}')
    labels = set().union(*(traces(m, c) for c in rows))
    counts = Counter(map(sum, labels))
    target = [min(comb(m,j), 2*ell) for j in range(m+1)]
    require([counts[j] for j in range(m+1)] == target,
            f'rank failure for {m},{ell}: {sorted(counts.items())} vs {target}')
    # Canonical representative of a split is the side containing point 0.
    splits = {tuple(i for i,v in enumerate(y) if v == y[0])
              for y in labels if len(set(y)) == 2}
    require(2*len(splits) == sum(target[1:-1]) and len(labels) == 2+2*len(splits),
            f'wrong growth at {m},{ell}')
    if m == 8 and 5 <= ell <= 34:
        require(len(splits) == 8 + min(2*ell,28) + min(2*ell,56) + ell, 'eight-point formula')
    if m == 9 and 5 <= ell <= 62:
        require(len(splits) == 9 + min(2*ell,36) + min(2*ell,84) + 2*ell, 'nine-point formula')
    return len(splits), len(labels)


def check(kind, data, verbose=False):
    lines = iter(data.splitlines())
    result = {}
    for m in ([2,3,4,5,6,7,10,11,12] if kind == 'extra' else [8,9]):
        limit, rem = divmod(comb(m, m//2), 2)
        limit += rem
        if kind != 'matching':
            columns = [next(lines, '') for _ in range(limit)]
        gap = []
        for ell in range(1, limit+1):
            if kind != 'matching':
                rows = columns[:ell]
            else:
                fields = next(lines, '').split()
                require(fields[:2] == [str(m), str(ell)], f'missing or wrong case {m},{ell}')
                rows = fields[2:]
            result[m,ell] = verify(m, ell, rows)
            if m < 2*ell < comb(m, m//2):
                gap.append(ell)
            if verbose:
                print(m, ell, *result[m,ell])
        if m in (8,9):
            require(gap == list(range(5, {8:35, 9:63}[m])), 'wrong gap')
        print(f'{kind}: m={m}, OK 1..{limit}, including {len(gap)} intermediate cases')
    require(next(lines, None) is None, 'extra certificates')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--directory', default='certs', type=Path)
    parser.add_argument('--table', action='store_true')
    options = parser.parse_args()
    a, b = [check(kind, (options.directory/(kind+'.txt')).read_text(), options.table)
            for kind in ('matching', 'nested')]
    require(a == b, 'independent tables disagree')
    check('extra', (options.directory/'extra.txt').read_text(), options.table)
