"""Verify large.bin via Jacobi's theta product and all Hecke columns."""
from pathlib import Path
from math import isqrt
import sys


def verify(data):
    level = 288
    bound = 16 * (level * 3//2 * 4//3) // 12
    if bound != 768 or len(data) != bound**2//12+1:
        raise ValueError('bound or length')
    # Check theta(-x) A(x) = product (1-x^(2i)), directly at each index.
    # j = k(3k-1) iff 12j+1 = (6k-1)^2 and the sign selects k.
    for j, val in enumerate(data):
        if val > 63:
            raise ValueError(f'noncanonical residue at {j}')
        s = isqrt(12*j+1)
        target = 0
        if s*s == 12*j+1:
            k = (1+(s if s % 6 == 5 else -s))//6
            target = (-1)**(k % 2)
        diff = val - target
        for i in range(1, isqrt(j)+1):
            diff += (2 if i % 2 == 0 else -2) * data[j-i*i]
        if diff % 64:
            raise ValueError(f'bad product at {j}')
    count = 0
    for m in range(1, bound+1):
        if m % 4 != 3 or m % 3 == 0:
            continue
        row = [0]*(bound+1)
        for d in range(1, m+1):
            if m % d:
                continue
            for h in range(1, bound//d+1):
                t = (m//d)*h
                if t % 12 == 1:
                    row[d*h] += pow(d, 15, 64)*data[t//12]
        if any(x % 64 for x in row):
            raise ValueError(f'bad transform {m}')
        count += 1
    if count != 128:
        raise ValueError('row count')


if __name__ == '__main__':
    path = Path(sys.argv[1]) if sys.argv[1:] else Path(__file__).with_name('large.bin')
    verify(path.read_bytes())
    print('PASS large: 49153 residues, 128 x 768 entries.')
