"""Closed intervals on an integer grid. Only standard library arithmetic."""
from math import isqrt
from fractions import Fraction

def require(test, msg):
    if not test:
        raise ValueError(msg)

S = 10**32

class I:
    __slots__ = ('lo','hi')
    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, 'bad interval')
        self.lo,self.hi = lo,hi
    def __repr__(self):
        return '[%d,%d]/10^32' % (self.lo,self.hi)
    def __add__(self, other):
        b = box(other)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__ = __add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self, other):
        return self + (-box(other))
    def __rsub__(self, other):
        return box(other) + (-self)
    def __mul__(self, other):
        b = box(other)
        p = (self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(p)//S,-((-max(p))//S))
    __rmul__ = __mul__
    def __truediv__(self, other):
        b = box(other)
        if b.hi < 0:
            return (-self)/(-b)
        require(b.lo>0,'zero denominator')
        return self * I(S*S//b.hi,-((-S*S)//b.lo))
    def __rtruediv__(self, other):
        return box(other)/self
    def sqrt(self):
        return I(isqrt(self.lo*S),isqrt(self.hi*S)+1)

def box(x):
    if isinstance(x,I):
        return x
    if type(x) is int:
        return I(x*S,x*S)
    require(type(x) is str,'expected rational string')
    q = Fraction(x)*S
    return I(q.__floor__(),q.__ceil__())

B = box('2.09')
D = box('.208')*B
coast = (2-box(2).sqrt()).sqrt()/2
ice,land,sea = map(box,('.4','.7','.94'))

# E is even about the equator, H regular at the pole.
N = 360
tail = I(0,1)
def coefficients(even):
    p = [box(1)]
    for j in range(1,N):
        k = 2*j-2 if even else j-1
        den = (k+1)*(k+2) if even else (k+1)**2
        p.append(p[-1]*((k*(k+1)+B/D)/den))
    require(all(0 < a.lo and a.hi <= 100*S for a in p),'series bound')
    return p
pe,ph = coefficients(True),coefficients(False)
# Sum 100 k s^(k-1) for k>=N bounded by 1/S.
zmax = Fraction(77,100)
require(100*S*zmax**(N-1)*(N/(1-zmax)+zmax/(1-zmax)**2)<1,'tail')

def poly(p,t):
    require(0 <= t.lo and 100*t.hi <= 77*S,'series argument')
    # Horner for polynomial and its derivative. All operands nonnegative.
    l,u = p[-1].lo,p[-1].hi
    dl,du = 0,0
    for a in reversed(p[:-1]):
        dl,du = l+t.lo*dl//S,u-((-t.hi*du)//S)
        l,u = a.lo+t.lo*l//S,a.hi-((-t.hi*u)//S)
    return I(l,u)+tail,I(dl,du)+tail

def H(x):
    h,d = poly(ph,(1-box(x))/2)
    return h,-d/2

def modes(x):
    e,de = poly(pe,x*x)
    h,dh = H(x)
    return e,2*x*de,h,dh

K = -H(0)[1]
def sun(x):
    return box('1.239')-box('.716')*x*x

def P(x,q):
    b = -box('.716')*q/(B+6*D)
    a = (box('1.239')*q+2*D*b)/B
    return a+b*x*x,2*b*x

def check_forcing():
    # Strict signs after subtracting the regional threshold.
    require((298*ice*sun(box(0))-203+10*B).hi<0,'ice')
    require((297*land*sun(coast)-203+B).lo>0,'land')
    require((297*sea*sun(box('.87'))-203+10*B).lo>0,'sea')
