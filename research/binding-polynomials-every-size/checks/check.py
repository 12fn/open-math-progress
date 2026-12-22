"""Exact determinant formula for bidegree (n,3). No dependencies."""
from collections import Counter
from itertools import permutations
from math import factorial
import sys


def det(a):
    """Integer elimination with Bareiss exact divisions, destroying a."""
    n = len(a)
    sign, last = 1, 1
    for k in range(n - 1):
        if not a[k][k]:
            j = next((j for j in range(k+1, n) if a[j][k]), None)
            if j is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                x = pivot*a[i][j]-a[i][k]*a[k][j]
                a[i][j], r = divmod(x, last)
                if r:
                    raise ArithmeticError("inexact division")
        last = pivot
    return sign*a[-1][-1]


def classes(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n+1):
        for tail in classes(n-i, i):
            yield (i,) + tail


def representative(partition):
    p = []
    denom = 1
    for length, number in Counter(partition).items():
        denom *= length**number * factorial(number)
        for _ in range(number):
            i = len(p)
            p.extend(range(i+1, i+length))
            p.append(i)
    return p, factorial(len(p))//denom


def count(n):
    hist = Counter()
    for part in classes(n):
        p, weight = representative(part)
        a = [[int(i == j) + (i == p[j]) for i in range(n)] for j in range(n)]
        for q in permutations(range(n)):
            b = [row[:] for row in a]
            for j, i in enumerate(q):
                b[j][i] += 1
            value, r = divmod(abs(det(b)), 3)
            if r:
                raise ArithmeticError("not divisible by 3")
            hist[value] += weight
    if sum(hist.values()) != factorial(n)**2:
        raise ArithmeticError("incorrect total weight")
    mv = sum(k*v for k, v in hist.items())
    return mv, 6*factorial(n)*mv, sorted(hist.items())


if __name__ == "__main__":
    for n in range(1, int(sys.argv[1]) + 1 if sys.argv[1:] else 7):
        volume, orbits, _ = count(n)
        if n <= 7:
            assert volume == (1, 6, 54, 1128, 34200, 1315440, 79737840)[n-1]
        print(n, volume, orbits, flush=True)
