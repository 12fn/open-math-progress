"""Generate auxiliary certificates via recursive affine substitution.
Lifting heights are formal ordered basis elements, one per term.
Each form has a free-variable part followed by a height part.
"""
import itertools
import json
from math import gcd
from functools import reduce
from pathlib import Path


def rows(n):
    def unit(i):
        return tuple(int(i == j) for j in range(3*n))

    def plus(a, b, k=1):
        return tuple(x+k*y for x, y in zip(a, b))

    zero = unit(-1)
    w = [unit(i) for i in range(n)]
    for s in (1, 2):
        a = [unit(i+s*n) for i in range(n)]
        yield [zero, a[0]] + [plus(x, y, 3) for x, y in zip(a, w)]
    for i in range(n):
        yield [zero] + [tuple(2*x for x in plus(w[i], unit(i+s*n))) for s in (1, 2)]
    for s in (1, 2):
        for i in range(1, n):
            yield [zero, unit(s*n), unit(s*n+i)]


def search(n):
    matrix = list(rows(n))
    h = sum(map(len, matrix))
    labels = iter(range(h))
    tagged = [[p+tuple(int(i == j) for i in range(h)) for p, j in
               zip(row, labels)] for row in matrix]
    # Rows receive consecutive labels in paper order.
    order = list(reversed(range(3*n)))
    chosen = [None]*(3*n)

    def diff(a, b):
        return tuple(x-y for x, y in zip(a, b))

    def eliminate(previous, pivot, k):
        # A positive scaling of each form preserves all comparisons.
        out = []
        for v in previous:
            if not v[k]:
                out.append(v)
                continue
            m, l = abs(pivot[k]), v[k]*(1 if pivot[k] > 0 else -1)
            r = tuple(m*x-l*y for x, y in zip(v, pivot))
            g = reduce(gcd, r)
            out.append(tuple(x//g for x in r) if g > 1 else r)
        return out

    def extend(t, space, slacks):
        if t == 3*n:
            yield [list(pair) for pair in chosen]
            return
        row = order[t]
        for a, b in itertools.combinations(range(len(tagged[row])), 2):
            eq, *gt = [diff(tagged[row][j], tagged[row][a])
                       for j in [b]+[i for i in range(len(tagged[row])) if i not in (a, b)]]
            for k, pivot in space:
                eq, *gt = eliminate([eq]+gt, pivot, k)
            k = next((i for i in range(3*n) if eq[i]), None)
            if k is None:
                continue
            sl = eliminate(slacks+gt, eq, k)
            if all(any(v[:3*n]) or next((x for x in v[3*n:] if x), 0) > 0 for v in sl):
                chosen[row] = (a, b)
                yield from extend(t+1, space+[(k, eq)], sl)

    return list(extend(0, [], []))


if __name__ == '__main__':
    result = {str(n): search(n) for n in range(1, 4)}
    Path('checks/cells.json').write_text(json.dumps(result, separators=(',', ':'))+'\n')
