"""Integer certificate for the compact region in proof.md. No floating point."""
from functools import lru_cache
from math import isqrt
import sys

# Units for the box coordinates and the two cubic coefficients respectively.
S = 10000
V = S**4
# (least radius, least cubic magnitude, greatest cubic magnitude)
BANDS = [(7500,0,1050), (6800,1050,1240), (6100,1240,1400),
         (5400,1400,1600), (4800,1600,1800), (4200,1800,2050)]
tree = []

def require(condition, message):
    if not condition:
        raise ValueError(message)

@lru_cache(maxsize=60000)
def peak(p,q):
    """Upper bound in units 1/V on max |1/2 + p/V exp(iA) - q/V exp(3iA)|."""
    # V^2 times squared modulus = C + L u - H u^2 - K u^3, u = cos A.
    C = V**2//4 + (p+q)**2
    L = V*(p+3*q)
    H = 4*p*q
    K = 4*q*V
    if L >= 2*H+3*K:
        return abs(V//2+p-q)
    # Floor of V times the root of the derivative in (0,1).
    j = (isqrt((H**2 + 3*K*L)*V**2) - H*V)//(3*K)
    require(0 <= j < V, 'root out of range')
    # Positive term at the upper end, negative terms at the lower end.
    value = C + (L*(j+1)*V**2 - H*j**2*V - K*j**3)//V**3
    return isqrt(value)+1

@lru_cache(maxsize=60000)
def lower(b,d):
    """Return a lower bound on the witness overlap, in units 1/V."""
    # Any t in [0,3/4] works for the bound. Use an approximate stationary point.
    i = (2*b*S)//(S//2 + isqrt(S*S//4 + 4*b*(b+3*d)))
    require(0 <= 4*i <= 3*S, 'witness out of range')
    # Numerator >= 1/2 + bt - dt^3 - t^7/125.  Here t=i/S.
    num = (V//2 + b*i*S**2 - d*i**3 - (V*i**7//(125*S**7)+1))
    # exp(-t^2/2) >= 1 - y + y^2/2 - y^3/6 for y=t^2/2.
    den = 48*S**6
    fac = den - 24*S**4*i**2 + 6*S**2*i**4 - i**6
    return max(V//2, num*fac//den), i

def verify(x,X,b,B,d,D):
    """Both ends included. Capital letters are right endpoints."""
    budget = S*S//4-b*b-6*d*d
    if budget < 0:
        tree.append('-')
        return 1
    # Upper bound on the tail in units 1/V, including the last three omitted terms.
    tail = ((isqrt(budget*V**2)+1)*103*X**5//(1000*S**6)+1) + 3*V//10000
    # It suffices that all four cubic corners lie strictly below this bound.
    witness, index = lower(b,D)
    target = witness*(16*S*S+x*x)**8//(16*S*S)**8 - tail
    if all(peak(p,q) < target
           for p in (B*X*S*S,b*x*S*S) for q in (d*x**3,D*X**3)):
        tree.append(str(index))
        return 1
    # Bisect one side. The priorities only affect running time.
    widest = max(X-x, B-b, D-d)
    require(widest >= 2, ('unproved box',x,X,b,B,d,D))
    if widest == X-x:
        tree.append('x')
        m = (x+X)//2
        return verify(x,m,b,B,d,D) + verify(m,X,b,B,d,D)
    if widest == B-b:
        tree.append('b')
        m = (b+B)//2
        return verify(x,X,b,m,d,D) + verify(x,X,m,B,d,D)
    tree.append('d')
    m = (d+D)//2
    return verify(x,X,b,B,d,m) + verify(x,X,b,B,m,D)

if __name__ == '__main__':
    total = 0
    for x,d,D in BANDS:
        tree.clear()
        count = verify(x,17000,0,5000,d,D)
        total += count
        print(' '.join(tree))
        print('PASS',x,d,D,count,file=sys.stderr)
    print('total leaves',total,file=sys.stderr)
