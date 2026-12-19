"""Verify small.txt from scratch with integer polynomial multiplication."""
from pathlib import Path
from math import gcd
import sys


def verify(data):
    lines = iter(data.splitlines())

    def require(expected):
        if next(lines, None) != expected.encode('ascii'):
            raise ValueError('expected ' + expected)

    # A[j] = [x^j] product_(s=1..192) (1+x^s)^2
    a = [1] + [0]*192
    for s in range(1, 193):
        for _ in (1, 2):
            for j in range(192, s-1, -1):
                a[j] += a[j-s]
    for j, c in enumerate(a):
        require(f'A {j} {c}')

    def shifted(t):
        return a[t//12] if t % 12 == 1 else 0

    if (a[6], a[11]) != (22, 128):
        raise ValueError('comparison with literal counts')
    # Entries displayed in the proof, in increasing order of the row index.
    diag = {7: (9, 0, 55), 11: (29, 0, 35), 19: (37, 0, 27),
            23: (25, 0, 39), 31: (33, 0, 31), 35: (27, 26, 11),
            43: (61, 0, 3), 47: (49, 0, 15)}
    pairs = 0
    for m in range(1, 49):
        if m % 4 != 3 or m % 3 == 0:
            continue
        for n in range(1, 49):
            value = 0
            for d in range(1, min(m, n) + 1):
                if n % d == 0 and m % d == 0:
                    value += d**15 * shifted((n//d)*(m//d))
            if n % 12 == m % 12:
                require(f'C {m} {n} {value}')
                pairs += 1
                if n == m:
                    first, last = shifted(m*m), m**15 * shifted(1)
                    middle = value-first-last
                    if (first % 64, middle % 64, last % 64) != diag[m]:
                        raise ValueError('diagonal table')
                elif gcd(m, n) != 1 or shifted(m*n) % 64:
                    raise ValueError('off diagonal')
            elif value != 0:
                raise ValueError('unexpected support')
            if value % 64:
                raise ValueError(f'nonvanishing pair {m}, {n}')
    if pairs != 32 or next(lines, None) is not None:
        raise ValueError('certificate length')
    # Redundant arithmetic audits. The proof derives these symbolically.
    for x in range(64):
        if x % 4 == 3 and (x**15+x*x+3*x+3) % 64:
            raise ValueError('multiplier')
    for j in range(1, 49):
        if j % 2 and j % 3 and (j*j-1) % 24:
            raise ValueError('unit square')
        u, v = 64 - 2*j, 2*j - 32
        if (u+v, u+2*v, 2*u+v) != (32, 2*j, 96-2*j):
            raise ValueError('eta orders')
    # Check the fixed-prime parameters quoted from Tang's (1.18).
    cases = [(7, 9, 6), (11, 93, 10), (19, 101, 7), (23, 89, 11),
             (31, 33, 6), (43, 125, 7), (47, 305, 11)]
    if {p for p, _, _ in cases} != set(diag)-{35}:
        raise ValueError('fixed-prime coverage')
    for p, c, exponent in cases:
        if (any(p % i == 0 for i in range(2, p)) or exponent < 6
                or (c + p**15) % 64 or (c-a[(p*p-1)//12]) % 2**exponent):
            raise ValueError('fixed-prime arithmetic')


if __name__ == '__main__':
    path = Path(sys.argv[1]) if sys.argv[1:] else Path(__file__).with_name('small.txt')
    verify(path.read_bytes())
    print('PASS small: 193 exact coefficients, 8 x 48 entries, 32 recorded sums.')
