# All inequalities in the proof of Theorem 1, for every r from 2 to 10000 and several k, with exact enclosures of the
# logarithms. The referee used the interval arithmetic of mpmath. This version uses fractions and the decimal module.
from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import ceil, floor
import random
random.seed(5); getcontext().prec = 60

def log(x, up):  # bound for the logarithm of the fraction x
    y = (Decimal(x.numerator)/Decimal(x.denominator))
    y = (y.next_plus() if up else y.next_minus()).ln()
    return F(y.next_plus() if up else y.next_minus())

def same(a, b):
    assert a == b
    return a

cases = 0; most_marks = most_count = F(0); least_primes = F(100)
for r in range(2, 10001):
    lo, hi = log(F(2*r), False), log(F(2*r), True)
    ks = {2, r, r+1, random.randint(2, r+1), random.randint(r, 300*r*r), 10**6*r**3}
    if r <= 60: ks |= set(range(2, 2*r+3))
    for k in sorted(ks):
        s = min(k, r)
        X, X1 = 512*s*r*r*lo, 512*s*r*r*hi
        h = same(ceil(2*k*(r-1)/X), ceil(2*k*(r-1)/X1))
        Y, Y1 = h*X, h*X1
        L = same(floor(Y/2), floor(Y1/2)); n = same(floor(2*r*Y), floor(2*r*Y1))
        assert X > 5000 and X > r and L >= k*(r-1) and 5*L >= 2*Y1 and L <= n
        M = (n-L)//L+1
        assert M == n//L and M <= 5*r
        count = s*M*(M+1)
        assert 2*count <= 55*s*r*r
        assert log(X1, True) <= 9*lo
        primes = 3*X/(5*log(X1, True))
        assert primes > 34*s*r*r and primes > count
        assert Y1 < 2*k*(r-1)+X1 and n < 4*k*r*(r-1)+1024*s*r**3*lo
        cases += 1
        most_marks = max(most_marks, F(M, r)); most_count = max(most_count, F(count, s*r*r)); least_primes = min(least_primes, primes/count)
print('cases', cases, 'largest M/r', float(most_marks), 'largest count/(s r^2)', float(most_count), f'least primes/count {float(least_primes):.4f}')
