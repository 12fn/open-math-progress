#!/usr/bin/env python3
"""Verify a proposed 0.3122 solution. Only the standard library and data are needed."""
from itertools import product
from pathlib import Path
import re
import sys


def read_data(path):
    lines = path.read_bytes().split(b'\n')
    if (len(lines) != 24 or lines[-1] or
        any(not re.fullmatch(b'[0-9a-f]{65}', s) for s in lines[:9]) or
        any(not re.fullmatch(b'[PN]{7}', s) for s in lines[9:23])):
        raise ValueError('invalid certificate format')
    # Binary strings in order of increasing bit index.
    bits = [format(int(s, 16), '0260b')[::-1] for s in lines[:9]]
    table = [row.decode('ascii') for row in lines[9:23]]
    return bits, table


def options(t):
    # The digit for removing k tokens specifies allowed numbers of surviving heaps.
    for slot, size in enumerate(t):
        for k, digit in enumerate((3, 1, 2, 2), 1):
            if size >= k:
                remaining = size - k
                if digit & (1 << int(remaining > 0)):
                    child = list(t)
                    child[slot] = remaining
                    yield tuple(child)


def check(path):
    bits, table = read_data(path)

    def is_p(t):
        a, b, x, y = t
        lo, hi = sorted((x,y))
        gap = hi - lo
        while lo >= 20:
            lo -= 7
        while gap >= 13:
            gap -= 7
        return bits[3*a + b][13*lo + gap] == '1'

    seen = set()
    for a, b, m, d in product(range(3), range(3), range(24), range(17)):
        for x, y in ((m, m+d), (m+d, m)):
            t = (a,b,x,y)
            expected = t != (0,0,0,0) and all(not is_p(u) for u in options(t))
            if is_p(t) != expected:
                raise ValueError(f'recurrence mismatch at {t}')
            if a == b == 2 and min(x,y) >= 3:
                i = (0 if abs(x-y) <= 4 else 7) + x % 7
                j = y % 7
                if (table[i][j] == 'P') != is_p(t):
                    raise ValueError(f'type mismatch at {t}')
                seen.add((i,j))

    if len(seen) != 98 or sum(row.count('P') for row in table) != 26:
        raise ValueError('type coverage or count mismatch')
    # Compare the checked table with Levinstein's Theorem 2.
    common = {(r,r) for r in (1,2,3,5,6)}
    for i,j in [(1,6), (2,4), (3,5)]:
        common.update([(i,j), (j,i)])
    for offset, special in [(0, {(0,0), (4,4)}), (7, {(0,4), (4,0)})]:
        actual = {(i,j) for i,j in product(range(7), repeat=2)
                  if table[offset+i][j] == 'P'}
        if actual != common | special:
            raise ValueError('disagreement with prior formula')
    if is_p((2,2,7,2)) or not is_p((2,2,14,2)):
        raise ValueError('sharpness witness mismatch')
    print('PASS: 9 x 24 x 17 representatives in both orders, 98 types, 26 P')
    print('PASS: prior formula agrees, y = 2 witnesses give N and P')


if __name__ == '__main__':
    if len(sys.argv) > 2:
        sys.exit('Usage: python3 check.py [certificate.txt]')
    try:
        check(Path(sys.argv[1]) if len(sys.argv) == 2 else
              Path(__file__).with_name('certificate.txt'))
    except (OSError, ValueError) as exc:
        sys.exit(f'REJECT: {exc}')
