"""Rational polynomial checks. No floating-point arithmetic or third-party libraries."""
from fractions import Fraction as F

# Multivariate polynomials in t,z,u over Q. Tuples record exponents.
class P(dict):
    def __init__(self, value):
        if isinstance(value, dict):
            super().__init__({k: F(v) for k, v in value.items() if v})
        else:
            super().__init__({(0,0,0): F(value)} if value else {})
    def __add__(self, other):
        d = self.copy()
        for k, v in P(other).items():
            d[k] = d.get(k, 0) + v
        return P(d)
    __radd__ = __add__
    def __neg__(self):
        return P({k: -v for k, v in self.items()})
    def __sub__(self, other):
        return self + (-P(other))
    def __rsub__(self, other):
        return -self + other
    def __mul__(self, other):
        d = {}
        for a, b in self.items():
            for c, e in P(other).items():
                k = tuple(i+j for i,j in zip(a,c))
                d[k] = d.get(k,0) + b*e
        return P(d)
    __rmul__ = __mul__
    def __pow__(self, n):
        assert n >= 0
        r = P(1)
        for _ in range(n):
            r = r*self
        return r
    def diff(self, i):
        d = {}
        for k, v in self.items():
            if k[i]:
                a = list(k)
                a[i] -= 1
                d[tuple(a)] = k[i]*v
        return P(d)
    def cut(self, n):
        return P({k:v for k,v in self.items() if k[0] <= n})

def positive(p):
    # Used only at strictly positive arguments.
    assert p and all(v > 0 for v in p.values()), p

def zero(p):
    assert not p, p

t,z,u = [P({e:1}) for e in [(1,0,0),(0,1,0),(0,0,1)]]
M = 1 + F(2,3)*t
Z = M + F(1,9)*t**3
N = lambda x: (1+t)*(x-t*x.diff(0))-x**2*(x-t)
zero(N(M)-F(4,27)*t**3)
positive(-N(Z))
zero((M-t)**2*(M+t)-(1-t**2)*(1+t)-F(32,27)*t**3)
print('OK  both inverse comparisons and cubic gap')

D = t*(1+t)
# D y' = -t^2 y/(1-y), z=t/(1-y), so D z'= D z/t - (z-t) z^2
p = z-t
dz = (1+t)*z - p*z**2
def dot(f):
    return D*f.diff(0) + dz*f.diff(1)
zero(dot(p)-p*(1+t-z**2))
zero(dot(p)*(1+t)-p*D-(1+t)*p*(1-z**2))
zero(dot(p*(1-z**2))-p*(1+t-(4+3*t)*z**2+3*z**4-2*t*z**3))
print('OK  derivative identities')

# chord at 1 between t^2 and z^2, clearing z^2-t^2
zero((1-t**2)*z**4+(z**2-1)*t**4-(z**2-t**2)*(1+(z**2-1)*(1-t**2)))
zero((1-t**2)*z**3+(z**2-1)*t**3-(z-t)*(z*(z+t)-t**2*(z**2-1)))
def gap(x):
    return ((3*(x**2-1)*(1-t**2)-2*t*(1+x))*(x+t)
            +2*t**3*(x**2-1))
positive(-gap(Z))
print('OK  chord identities and strictly negative upper bound after clearing Z+t')

# log(1+h)-h, through order five in t
def psi(h):
    return sum(F((-1)**(k+1),k)*h**k for k in range(2,6)).cut(5)
h = -t+F(2,3)*t**2-F(4,9)*t**3+F(44,135)*t**4
zero(psi(h)-psi(t))
# u denotes a=y0/(1-y0). Check change d=y-y0, log(1+d/y0)-d.
r = (-F(1,2)*t**2+F(1,3)*t**3+(-F(1,4)+F(1,8)*(1+u)**2)*t**4)
zero((r-F(1,2)*((1+u)*r)**2-psi(t)).cut(4))
assert F(44,135)-F(4,3)*F(1,8) == F(43,270) > 0
print('OK  tied expansion through degree four and positive equality margin')

# Strict witness for five modes, edge^2/(2 variance) = 71/20.
def exp_bounds(x):
    assert 0 < x < 10
    total = term = F(1)
    for j in range(1,9):
        term *= x/j
        total += term
    # From the first omitted term, ratios are at most x/10.
    return total, total+term*x/9/(1-x/10)

w = [F(1),F(199,200),F(99,100),F(197,200)]
B = F(71,20)
b = [F(1),F(9,10),F(86,100),F(83,100)]
assert sum(b)>B
for x,v in zip(b[1:],w[1:]):
    assert x*exp_bounds(1-x)[1]<v
U,y = F(14,5),F(6,25)
assert U+3*y<B and U<y*min(w)*exp_bounds(U-y)[0]
print('OK  four distinct weights, five modes by strict rational margins')
