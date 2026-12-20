#!/usr/bin/env python3
"""Upper bound for the sample by the proved class invariant, independently
of the candidate search and of the C++ lower bound. Reads small.txt."""
from pathlib import Path
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def invariant(heaps):
    n = [heaps.count(k) for k in range(13)]
    a = n[1] + n[4] + n[6] + n[9]
    b = n[3] + n[4] + n[8] + n[9]
    c,e,h,i,j = n[5], n[7], n[10], n[11], n[12]
    common = ((a+i)%2, (b+c+h)%2, (b+e+j)%2,
              b+h+e+j == 0 and i == 0, b+h+e+j == 0 and i == 1)
    if b+c+h:
        return common
    # The longer tuple records b=c=h=0.
    return common + (e-j, i == 0, e == j == 0, (e,j) == (1,0), (i,e,j) == (0,0,1))


def sample(x=(), room=38):
    yield x
    if len(x) < 5:
        for k in range(x[-1] if x else 1, min(12,room)+1):
            yield from sample(x+(k,), room-k)


def verify(path):
    lines = Path(path).read_text().splitlines()
    require(lines[0].split() == ['56','19'] and len(lines) == 80, 'shape')
    def position(line, signed=False):
        fields = line.split()
        if signed:
            fields.pop()
        length,*heaps = map(int,fields)
        require(length == len(heaps) <= 5 and all(1 <= t <= 12 for t in heaps), 'board')
        return tuple(sorted(heaps))
    rows = [position(s,True) for s in lines[20:76]]
    first,second,test = map(position,lines[76:79])
    require(first in rows and first == (7,)*3 and second == (7,)*5
            and test == (1,12,12,12,12) and lines[79] == 'NP', 'extension')
    rows.append(second)
    require(all(sum(x) <= 38 for x in rows), 'weight')
    keys = {invariant(x) for x in rows}
    require(len(keys) == 57, 'duplicate class')
    count = 0
    for x in sample():
        require(invariant(x) in keys, 'unrepresented class')
        count += 1
    require(count == 5004, 'sample size')
    print('PASS: 57 class invariants cover the 5004 positions')


if __name__ == '__main__':
    try:
        verify(sys.argv[1])
    except (OSError, ValueError, IndexError) as exc:
        sys.exit(f'REJECT: {exc}')
