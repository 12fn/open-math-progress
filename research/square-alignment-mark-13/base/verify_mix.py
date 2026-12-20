#!/usr/bin/env python3
"""Test a distribution on square marks at every individual signed shift."""
from collections import Counter
from pathlib import Path
import sys

root = Path(__file__).resolve().parent / 'certificates'


def verify(n, path):
    target = {13:58, 17:95}[n]
    counts = Counter()
    mass = peak = 0
    for line in path.read_text(encoding='ascii').splitlines():
        weight, bits = line.split()
        w = int(weight)
        if w <= 0 or len(bits) != n*n or set(bits) != {'0','1'}:
            raise ValueError('bad mixture')
        points = [divmod(i,n) for i,b in enumerate(bits) if b == '1']
        # Reflect in the vertical axis or leave unchanged, then take four rotations.
        for mirror in range(2):
            for _ in range(4):
                mass += w
                peak += len(points)*w
                for i,j in points:
                    for a,b in points:
                        if (i,j) != (a,b):
                            counts[a-i,b-j] += w
                points = [(n-1-j,i) for i,j in points]
            points = [(i,n-1-j) for i,j in points]
    if mass == 0 or peak - max(counts.values(),default=0) <= target*mass:
        raise ValueError('mixture does not clear threshold')
    print(f'n={n}: minimum expected shift distance = {peak-max(counts.values(),default=0)}/{mass} > {target}')


if __name__ == '__main__':
    if len(sys.argv) == 3:
        verify(int(sys.argv[1]),Path(sys.argv[2]))
    else:
        for n in (13,17):
            verify(n,root/f'{n}.mix')
