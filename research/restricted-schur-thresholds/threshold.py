"""First k for both summand conventions. Only integer arithmetic is used."""
from math import isqrt
import sys


def threshold(l):
    if l < 3:
        raise ValueError("ell must be at least 3")
    c = l*(l-1)//2
    m = int(l >= 5)
    for s in range(1, l):
        a = l+c-s*(l-1-s)
        b = (l-1)*(l-2)*s//2-(l-1)*s*s-c
        if b <= 0:
            continue
        r = (isqrt(a*a+4*b)-a)//2
        if r*(a+r) < b:
            r += 1
        m = max(m, r)
    return l+m


if __name__ == "__main__":
    for l in map(int, sys.argv[1:]) if sys.argv[1:] else range(3, 101):
        print(l, threshold(l))
