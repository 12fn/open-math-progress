"""Standalone rational verification of all estimates in the analysis.
No transcendental library is called. Python 3 standard library only.
"""
import json
import math
import sys
from fractions import Fraction as Q

def require(test, reason):
    if not test:
        raise ValueError(reason)

class I:
    def __init__(self, a, b=None):
        self.a, self.b = Q(a), Q(a if b is None else b)
        require(self.a <= self.b, 'reversed interval')
    def __neg__(self):
        return I(-self.b, -self.a)
    def __add__(self, x):
        x = interval(x)
        return I(self.a + x.a, self.b + x.b)
    __radd__ = __add__
    def __sub__(self, x):
        return self + (-interval(x))
    def __rsub__(self, x):
        return interval(x) + (-self)
    def __mul__(self, x):
        x = interval(x)
        vals = [a*b for a in (self.a,self.b) for b in (x.a,x.b)]
        return I(min(vals),max(vals))
    __rmul__ = __mul__
    def __truediv__(self, x):
        x = interval(x)
        require(x.a > 0, 'reciprocal domain')
        return self*I(1/x.b,1/x.a)
    def __rtruediv__(self, x):
        return interval(x)/self
    def __lt__(self, x):
        return self.b < interval(x).a
    def __gt__(self, x):
        return self.a > interval(x).b

def interval(t):
    return t if isinstance(t,I) else I(t)

grid = 10**38

def sqrt(t):
    t = interval(t)
    def down(x):
        return math.isqrt(x.numerator*grid**2 // x.denominator)
    return I(Q(down(t.a),grid),Q(down(t.b)+1,grid))

def z(t):
    # Taylor polynomials of orders 59 and 60 bound exp(-x) from
    # below and above by the signed remainder. Round outwards.
    t = interval(t)
    require(t.a >= 0, 'exp domain')
    def partial(x, degree):
        p = Q(1)
        for k in range(degree,0,-1):
            p = 1-p*x/k
        return p
    return I(Q(math.floor(partial(t.b,59)*grid),grid),
             Q(math.ceil(partial(t.a,60)*grid),grid))

def H(t):
    return z(t)*(4+3*t+t*t)

def deficit(t):
    return z(t)*(3+2*t+t*t/2)

a,b = I('1.54'), I('2.4')
p,q = I('1.459'), I('1.46')
K = 3*p-4

def estimates():
    lo,hi = I('2.496'),I('2.497')
    require(H(lo)>q and H(hi)<q and H(2)>q and H(3)<p, 'B critical point')
    M = I('.045')
    require(z(lo)*(q-deficit(hi)) < M and M < z(a)*z(a), 'B bound')
    require(z(a)*(5+4*a+2*a*a)>2*q, 'A concavity')
    require(z(a)*(H(a)-2*p)+M<0, 'A derivative at a')
    require(p-5*z(b)>0 and p*p/8+3*p*z(b)/4+z(b)*z(b)/8<K, 'far bound')
    for x,y in [(a,I('.7')),(b,I(0))]:
        Z = z(x)
        C = 3+x+x*x/2
        f = K - 2*p*Z + Z*Z*C
        fp = -2*p + Z*(5+x+x*x)
        require(f > 0 and fp < 0 and 2*f*(4-x+x*x)-fp*fp < 0, 'sqrt concavity')
        mu = 2*Z*sqrt(C-3) - sqrt(f)/2
        g = Z*(1/z(y)+z(y)*(C+2*y+y*y/2))+2*sqrt(f*(1+y))
        gp = Z*(1/z(y)+z(y)*(2-C-y-y*y/2))+sqrt(f/(1+y))
        require(mu>I('.2') and g-gp*gp/(2*mu)>I('1.52'), 'endpoint lower bound')
    print('All auxiliary inequalities verified')

def check(boxes):
    require(len(boxes)==2, 'two endpoints required')
    left,right = [Q(row['ratio']) for row in boxes]
    require(Q('.68523537308737325534163')<left<right<Q('.68523537308737325534164'),
            'target enclosure')
    for i,row in enumerate(boxes):
        c = I(1/Q(row['ratio']))
        require(p<c and c<q, 'parameter range')
        L, X = I(*row['l']), I(*row['x'])
        require(2<L and L<3 and 0<X and X<a, 'critical point range')
        require(H(L.a)>c and H(L.b)<c, 'l bracket')
        B = z(L)*(c-deficit(L))
        def slope(t):
            return z(t)*(H(t)-2*c)+B
        require(slope(X.a)>0 and slope(X.b)<0, 'x bracket')
        F = 4-3*c+z(X)*(2*c-deficit(X))+X*B
        require(F<0 if i==0 else F>0, 'extremum sign')
        print('Verified extremum', '< 0' if i==0 else '> 0', 'at rho', row['ratio'])

if __name__ == '__main__':
    estimates()
    with open(sys.argv[1] if len(sys.argv)>1 else 'roots.json') as f:
        check(json.load(f))
