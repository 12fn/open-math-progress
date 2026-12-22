"""Exact checks for PROOF.md, using integers and rational numbers only."""
from fractions import Fraction as Q
from math import comb

def check(condition):
    if not condition:
        raise ArithmeticError("certificate failed")

# Expand the right exterior polynomial for m = 1/4.
def right(e):
    m = Q(1,4)
    a = 1-m
    q = 3*e/2
    c = [0]*10
    for scale, shift, power in [(a,4,4),(1,5,4),(-a,4,2),(-m,2,4),
                                (q*a**3,4,0),(q*m**3,0,4)]:
        for i in range(power+1):
            c[i+shift] += scale*comb(power,i)
    return c

lo, hi = Q('0.77487606'), Q('0.77487608')
b = Q('0.36160559')
v = sum(c*b**i for i,c in enumerate(right(lo)))
check(v < -Q(85,10**11))
print('P_low(b) =',v)
c = right(hi)
for name, coeffs in [
    ('(1+z)^9 P_high(bz/(1+z))',
     [sum(c[j]*b**j*comb(9-j,i-j) for j in range(i+1)) for i in range(10)]),
    ('P_high(b+z)',
     [sum(c[j]*b**(j-i)*comb(j,i) for j in range(i,10)) for i in range(10)])]:
    check(min(coeffs)>0)
    print(name, 'minimum coefficient =',min(coeffs))
check(3*lo/2*Q(3,4)**2 > Q(3,5))

# Separately isolate the critical distance using the unscaled quotient.
for u, sign in [(Q('.3616055903'),1), (Q('.3616055904'),-1)]:
    d, a, p = Q(1,4), Q(3,4), 1+u
    N = d/u**2-u-a*(1-p**-2)
    D = d**3/u**4+a**3/p**4
    S = (-2*d/u**3-1-2*a/p**3)*D + 4*N*(d**3/u**5+a**3/p**5)
    check(N>1 and sign*S>Q(3,10**9))
    print('distance',u,'N > 1, sign of derivative',sign)

# Verify the two positivity expansions by evaluation on an interpolation grid.
# Degree bounds are 15 in X, 3 in Y. No numerical fitting.
def G(t,A):
    p,s = 1+t,1-t
    return ((3-t*t)*s*s*(p**4*A**3+t**4)
            -(1+6*t*t+t**4)*((A-t**3*(1+A)-t*t)*p*p+t*t))

def coefficients(values):
    # Newton forward differences. basis = binomial(X, j) in the j-th pass.
    coeff = [0]*len(values)
    basis = [1]
    for j in range(len(values)):
        for i,w in enumerate(basis):
            coeff[i] += w*values[0]
        basis = [(l-j*r)*Q(1,j+1) for l,r in zip([0]+basis,basis+[0])]
        values = [b-a for a,b in zip(values,values[1:])]
    check(all(Q(v).denominator == 1 for v in coeff))
    return list(map(int,coeff))

for side in (0,1):
    grid = []
    for x in range(16):
        t = Q(1+side*x,2+x)
        grid.append(coefficients([(2+x)**9*G(t,(1+side*x)**2+y) for y in range(4)]))
    for i,row in enumerate(zip(*grid)):
        c = coefficients(list(row))
        check(min(c)>=0 and c[1]>0 and (c[0]==0 if i==0 else c[0]>0))
        while c[-1]==0:
            c.pop()
        print('side',side,'Y^'+str(i),c)

# Some bounds used for the off-axis count.
H3 = Q(3,5)**3*Q(2,5)**2
check(H3 < Q(326,1000)**3)
check(H3 < Q(2,3)**3*Q(11,32)**2)
r = Q(43,100)
check(r*r*(1-r**3)>Q(1,6))
check(Q(10,9)<Q('1.055')**2 and Q(2,3)<Q('.852')**2*(1-Q('.43')**3))
check(Q('1.055')*Q('.7')+Q('.852')*Q('.3')<1)
print('All exact checks passed.')
