#!/usr/bin/env python3
"""Count ordered pairs of distinct filled pixels by their signed difference."""
import sys
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parent / 'certificates'
# printed target, weight, sidelobe, distance, multiplicity
DATA = {13:(52,100,43,57,2), 14:(56,118,52,66,16), 15:(62,132,57,75,20),
        17:(84,172,78,94,8), 19:(96,211,95,116,28)}


def require(condition, why):
    if not condition:
        raise ValueError(why)


def verify(n, path):
    rows = path.read_text(encoding='ascii').splitlines()
    require(len(rows) == n and all(len(row) == n and set(row) <= {'0','1'} for row in rows),
            'malformed grid')
    require(rows == [''.join(row) for row in zip(*rows)], 'not symmetric')
    points = [(i,j) for i,row in enumerate(rows) for j,c in enumerate(row) if c == '1']
    shifts = Counter((a-i,b-j) for a,b in points for i,j in points if (a,b)!=(i,j))
    p = len(points)
    s = max(shifts.values(), default=0)
    hist = Counter(shifts.values())
    hist[0] += (2*n-1)**2 - 1 - len(shifts)
    if n == 7:
        require(rows == ['1110111','1001101','1000111','0100010','1110001','1011001','1110111'],
                'differs from transcription of Michel Example 5.2')
        require((p,s,p-s,hist[s]) == (30,14,16,4), 'wrong example score')
        print('Michel Example 5.2: p=30, s=14, Q=16 < 18')
        return
    target, *expected = DATA[n]
    require(4*n-6 < target, "circulant comparison")
    require([p,s,p-s,hist[s]] == expected and p-s > target, 'wrong counts or score')
    print(f'n={n}: p={p}, s={s}, Q={p-s} > {target}, worst shifts={hist[s]}')
    return [hist[k] for k in range(s+1)]


if __name__ == '__main__':
    if len(sys.argv) == 3:
        verify(int(sys.argv[1]),Path(sys.argv[2]))
    else:
        require(len(sys.argv) == 1, 'usage: verify_grid.py [n path]')
        verify(7, ROOT / 'ex52.grid')
        for n in DATA:
            h = verify(n, ROOT / f'{n}.grid')
            print('multiplicities in increasing overlap order:', *h)
