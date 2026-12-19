"""Create the two certificates in this directory. No imports from checkers."""
from pathlib import Path
from math import gcd

BASE = Path(__file__).resolve().parent


def coefficients(last, modulus=None):
    # Solve E(x) Y = E(x^2)^2, then E(x) A = Y, E = Euler's product.
    pent = []
    i = 1
    while (lo := i * (3*i - 1) // 2) <= last:
        sign = -1 if i % 2 else 1
        pent.extend([(lo, sign), (lo+i, sign)])
        i += 1
    a = [0] * (last+1)
    for j, u in [(0, 1)] + pent:
        for k, v in [(0, 1)] + pent:
            if 2*(j+k) > last:
                break
            a[2*(j+k)] += u*v
    for _ in range(2):
        for n in range(last+1):
            x = a[n]
            for j, u in pent:
                if j > n:
                    break
                x -= u*a[n-j]
            a[n] = x if modulus is None else x % modulus
    return a


def entries(a, bound):
    for m in range(1, bound+1):
        if m % 12 not in (7, 11):
            continue
        for n in range(m % 12, bound+1, 12):
            g = gcd(m, n)
            y = sum(d**15 * a[(m*n//(d*d)-1)//12]
                    for d in range(1, g+1) if g % d == 0)
            if y % 64:
                raise ValueError((m, n, y))
            yield m, n, y


if __name__ == '__main__':
    small = coefficients(192)
    with (BASE/'small.txt').open('w', encoding='ascii') as out:
        for i, u in enumerate(small):
            print('A', i, u, file=out)
        for m, n, y in entries(small, 48):
            print('C', m, n, y, file=out)
    large = coefficients(768**2//12, 64)
    rows = list(entries(large, 768))
    print('Large box, pairs in the possible support:', len(rows))
    (BASE/'large.bin').write_bytes(bytes(large))
