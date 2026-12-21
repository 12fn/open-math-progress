"""Convergent integer-only alternative, proof.md §10. The fine grid is faster for accuracy."""
from fractions import Fraction as F
from math import isqrt
import sys


def positive(n, fee, scale):
    # V_i(s) * scale * 2^(n-i) at reachable positions -i,-i+2,...,i.
    row = [scale*max(0,s) for s in range(-n,n+1,2)]
    for i in reversed(range(n)):
        charge = fee << (n-i)
        row = [max(0,x+y-charge) for x,y in zip(row,row[1:])]
    return row[0] > 0


def bounds(m):
    if m < 32:
        raise ValueError('use m >= 32')
    n = m*m
    b = isqrt(4*(n-1).bit_length()-1)+1
    a = 2*b*m
    assert 2*a <= n
    # Cost q/(m*n) per step tests walk coefficient q/n.
    lo, hi = 0, n
    while hi-lo > 1:
        q = (lo+hi)//2
        if positive(n,q,m*n):
            lo = q
        else:
            hi = q
    l, u = F(lo,n), max(F(1,4),F(hi,n))
    lower = l*(1-F(1,n**4))/(1+F(a+2*m,n))
    upper = u*(1+F(2*a,n-a))/(1-F(16,n))+F(4,m)
    return (l,F(hi,n)), (max(lower,F(39,100)),min(upper,F(1)))


if __name__ == '__main__':
    m = int(sys.argv[1]) if len(sys.argv)>1 else 32
    for label,(l,u) in zip(('scaled walk ratio','Brownian ratio'),bounds(m)):
        print(label, 'in', '[{}, {}]'.format(l,u))
