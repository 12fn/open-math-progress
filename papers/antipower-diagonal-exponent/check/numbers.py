"""Where the bounds of the paper become better than others, and the inequalities of Section 4 at many r.
Logarithms are enclosed between neighbouring 150-digit decimals. The comparison in item 3 is a floating-point estimate."""
import math, random
from decimal import Decimal, getcontext
from fractions import Fraction as F
getcontext().prec = 150

def log(x):
    y = Decimal(x).ln()
    return F(y.next_minus()), F(y.next_plus())

# 1. The explicit bound at k = r against Burcroff's (r^3-r^2+r)r(r-1)/2.
def better(r):
    return 4*r*r*(r-1)+1024*r**4*log(2*r)[1] < (r**3-r*r+r)*r*(r-1)//2
r = 4
while not better(r): r += 1
assert all(better(q) for q in range(r, r+20000))
print('1. explicit bound beats the quintic bound from r =', r)

# 2. r^4/(2^c log r) against r^3, for the constant of the paper and for the earlier one.
for c in (36, 44):
    lo, hi = 2, 2**80
    while hi-lo > 1:
        m = (lo+hi)//2
        if m > 2**c*log(m)[1]: hi = m
        else: lo = m
    print(f'2. r^4/(2^{c} log r) exceeds r^3 from about r = 2^{math.log2(hi):.1f}')

# 3. (5/4)*512*10^4*r^4*loglog r against 1024*r^4*log(2r), as a function of x = log r.
x = 10.0
while 1.25*512e4*math.log(x) > 1024*(x+math.log(2)): x *= 1.0001
print(f'3. the log log bound can win only from about log r = {x:.0f}, a number r with about {x/math.log(10):.0f} digits')
assert 9*F(5, 2)**2*40*2 == 4500 <= 10**4

# 4. All numerical inequalities used in Section 4, exactly.
random.seed(1)
count = 0
for e in range(32, 400):
    for r in [2**e, 2**(e+1)-1]+[random.randrange(2**e, 2**(e+1)) for _ in range(20)]:
        lo, hi = log(r)
        a, a2 = (math.floor(F(r)/(512*v)) for v in (hi, lo))
        assert a == a2
        E, FF, H = r//4096, r//8, 0
        while 128*4**(H+1) <= r: H += 1
        assert r < 512*4**H and 128*4**H <= r and H >= 12
        assert a >= 4 and a >= F(r)/(1024*lo) and 2*4096*E >= r and 16*FF >= r
        p = [a*4**h for h in range(H+1)]; L = [E*x for x in p]; S = [L[0]]
        for h in range(1, H+1): S.append(2*S[-1]+L[h])
        T, n = L[H], FF*S[H]
        assert all(S[h]*2**h == L[h]*(2**(h+1)-1) for h in range(H+1))
        assert F(r)**4/(2**36*lo) < FF*T <= n < F(r*T, 4) and n < r**4
        assert FF < r-5 and E*p[H]+10 <= r*p[H] and 128*p[H] <= a*r and r-12 >= a and L[0] >= 28
        assert F(3*r, 128)-10 > a and 32*E*128 <= r and 128*T <= r*L[0]
        assert F(r, 32*a) >= 16*hi and F(r*r, 4096*p[H]) >= 16*hi
        count += 1
print('4. inequalities of Section 4 hold for', count, 'values of r from 2^32 to 2^400')
