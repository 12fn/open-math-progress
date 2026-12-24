"""The numerical inequalities in the proof of the matching lemma, in exact rational arithmetic."""
from fractions import Fraction as F
from math import factorial, isqrt, prod

p = [a for a in range(11, 10001) if all(a % d for d in range(2, isqrt(a)+1))]   # 11, 13, 17, ...
D = lambda r, d: prod((1-F(d, a) for a in p[:r]), start=F(1))
P = lambda r: prod(p[:r])

s2, s1 = sum(F(1, a*a) for a in p)+F(1, 10000), sum(F(1, a) for a in p if a <= 512)
assert s2 < F(31, 1000) and s1 < 1
print(f'(L1) sum of 1/p^2 < {float(s2):.6f} < 0.031, sum of 1/p up to 512 = {float(s1):.6f} < 1')

miss = 3*(F(31, 1000)+F(2, 512)+F(1, 1024))+F(3, 512)
assert miss < F(114, 1000) < F(138, 1000)*F(862, 1000)
print(f'(L2) share of forbidden pairs at most {float(miss):.6f} < 0.114 < 0.138*0.862 = 0.118956')

for j in range(9, 24):
    r = max(i for i in range(12) if P(i) <= 430*2**(j+1))
    k = {9: 2, 10: 3, 11: 3, 12: 4, 13: 4}.get(j, r)
    low = D(k, 3)-sum(F(3, a) for a in p[k:r])-F(4**k-1+3*(r-k), 2**j)
    assert k <= r and low > F(138, 1000)
    print(f'(L3) j={j:2} r={r} k={k} bound {float(low):.5f} > 0.138')
right = 1-sum(F(1, a) for a in p[:18])-F(18, 512)
assert P(19) > (430*2**24)**3 and right > F(138, 1000)
print(f'(L4) at most 18 primes on the right, bound {float(right):.5f} > 0.138')

for d, R, b in ((3, 7, 1), (1, 18, 3)):
    assert 10*(1+d)**R < 2**24*D(R, d)
    assert (4300*(1+d)**(R+1))**b < P(R+1)*D(R+1, d)**b
    assert all(a*(1-F(d, a))**b > (1+d)**b for a in p)
    print(f'(L5) d={d}: both error bounds hold with R={R}')
assert 11*((1-F(3, 11))**-2-1) < 10 and 11*((1-F(1, 11))**-6-1) < 10
print('(L6) both factors are at most 1+10/p at p = 11')

def exp_above(x):
    """An upper bound for e^x: the series to degree 12, then a geometric series."""
    return sum(x**i/factorial(i) for i in range(13))+x**13/factorial(13)/(1-x/14)
assert exp_above(F(31, 100)) < F(137, 100) and exp_above(F(10, 3)) < 30 and 430 < 21**2
assert F(137, 100)+F(21, 4096)*30 < F(154, 100) and F(154, 100)/F(81, 100) < 2
print('(L7) mean of 1/D^2 below 1.54, and 1.54/0.81 < 2')
assert 505+420*51 < 430*51
print('labels: 505+420m < 430m from m = 51 on')
