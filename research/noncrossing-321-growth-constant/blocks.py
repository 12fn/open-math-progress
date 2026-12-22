"""Finite-alphabet block recurrence. Compare against brute.py and Cowan's Table 1."""
from functools import cache
from math import comb
from pathlib import Path

@cache
def W(i,j):
    if i==0 or j==0: return 1
    return sum(W(i-1,k) for k in range(j+1))+sum(W(k,j-1) for k in range(i+1))

def gap(j,s):
    return comb(j+s-1,s) if j else int(s==0)

@cache
def paths(n,h):
    assert 0<=h<=n
    if n==0: return 1
    total=0
    if h:
        for j in range(n-h+1):
            for s in range(n-h-j+1):
                total+=gap(j,s)*paths(n-1-j,h-1+s)
    for b in range(h,n):
        total+=sum(paths(n-1-i,b-i) for i in range(b+1))
        for j in range(1,n-b):
            total+=W(b,j)*sum(gap(j,s)*paths(n-1-b-j,s) for s in range(n-b-j))
    return total

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    table=[1,1,4,19,96,510,2814,15975,92674,546670,3267158,19730198,
           120155182,736797618,4544082944,28160834911,175241416386]
    direct=[tuple(map(int,s.split())) for s in Path('brute.out').read_text().splitlines()]
    assert direct==[(n,paths(n,0)) for n in range(7)]
    for n,a in enumerate(table):
        assert paths(n,0)==a
        print(n,paths(n,0))
