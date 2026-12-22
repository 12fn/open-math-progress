"""Check the two rational enclosures. Standard library only. Low power first."""
from fractions import Fraction as F
from math import comb, factorial
import sys

def power(s,k):
    # (2sx - 5sx^2/4)^k / k!
    return [F(0)]*k+[s**k*comb(k,j)*2**(k-j)*F(-5,4)**j/factorial(k)
                    for j in range(k+1)]

def exp_bounds(s,inverse=False):
    # z=sF in [0,3]. Odd and even truncations for exp(-z).
    # Positive tail for exp(z) bounded by twice its first term.
    p=[F(0)]*65
    for k in range(32):
        for j,c in enumerate(power(s,k)):
            p[j]+=c if inverse or k%2==0 else -c
    return p,[a+(2 if inverse else 1)*b for a,b in zip(p,power(s,32))]

def integral(p):
    return sum(v/(i+1) for i,v in enumerate(p))

def times(p,q):
    out=[F(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]+=a*b
    return out

def slope(s,side):
    bounds=exp_bounds(s)
    return integral(bounds[side])-integral(times(bounds[1-side],power(s,1)))

def numerator(q,e):
    # Multiply the integrated polynomials first, then divide by x and 1-x.
    left=[F(0)]+[v/(i+1) for i,v in enumerate(q)]
    right=[integral(q)]+[-v for v in left[1:]]
    prod=times(left,right)
    if prod[0] or sum(prod): raise ArithmeticError('endpoint cancellation')
    for j in range(2,len(prod)):
        prod[j]+=prod[j-1]
    return integral(times(prod[1:-1],e))

def require(cond,msg):
    if not cond: raise ValueError(msg)

def check(path):
    with open(path) as src: a,b,c,d=map(F,src.read().split())
    require(2<a<b<3 and b-a<=F(1,10**18),'size resolution')
    require(1<c<d<2 and d-c<=F(1,10**14),'time resolution')
    require(slope(a,0)>0 and slope(b,1)<0,'stationary point')
    lower,upper=exp_bounds(b)[0],exp_bounds(a)[1]
    # At 0<=z<=3 the negative-exponential lower polynomial is positive:
    # exp(-z)>=1/27, error <=3^32/32!
    require(27*3**32<factorial(32),'positivity')
    low=numerator(lower,exp_bounds(a,True)[0])/integral(upper)
    high=numerator(upper,exp_bounds(b,True)[1])/integral(lower)
    require(c<low<=high<d,'conditional time')
    print('accepted size and conditional time')

if __name__=='__main__': check(sys.argv[1])
