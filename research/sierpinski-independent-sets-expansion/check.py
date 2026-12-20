"""Independent checker. No generator imports or floating-point arithmetic.

Solve the involution recurrence in series, then average the upper
comparison by Poisson factorial moments. Also verify every intermediate
field of the lower certificate using polynomial identities.
"""
import json
import sys
from fractions import Fraction as F
from math import comb, factorial


def require(ok, label):
    if not ok:
        raise ValueError(label)


# Q[t]/(t^6). In particular, t^(-2) times a numerator is used only
# through degree three. Multiplication is ordinary truncated convolution.
class Poly(tuple):
    def __new__(cls, seq):
        a = [F(x) for x in seq]
        return tuple.__new__(cls, (a + [F(0)]*6)[:6])

    def __add__(self, b):
        b = const(b)
        return Poly(x+y for x,y in zip(self,b))

    __radd__ = __add__

    def __neg__(self):
        return Poly(-x for x in self)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        b = const(b)
        return Poly(sum(self[j]*b[i-j] for j in range(i+1)) for i in range(6))

    __rmul__ = __mul__

    def __pow__(self, n):
        require(type(n) is int and n >= 0, 'nonnegative integer power')
        return one if n == 0 else self * self**(n-1)

    def exp(self):
        require(self[0] == 0, 'exp domain')
        # y' = x'y for y = exp x
        y = [F(1)]
        for i in range(1,6):
            y.append(sum(j*self[j]*y[i-j] for j in range(1,i+1))/i)
        return Poly(y)

    def log(self):
        require(self[0] == 1, 'log domain')
        return sum(((-1)**(j-1)*F(1,j)*(self-1)**j for j in range(1,6)), zero)


def const(c):
    return c if isinstance(c,Poly) else Poly([c])


zero, one, t = const(0), const(1), Poly([0,1])


def shifted(k, coeffs):
    # Remove -k/2 log n from log I_(n-k) - log I_n.
    # Evaluate sqrt(1-kt^2) one extra degree before division by t.
    root = Poly([1,0, -F(k,2),0,-F(k*k,8)])
    shift_root = Poly([0,root[2],0,root[4],0,k*root[4]/2])
    # Integral of -(1/2) log(1-xt^2) from x=0 to k
    shift_main = sum((F(k**(j+1),2*j*(j+1))*t**(2*j) for j in (1,2)),zero)
    inv_root = one + (1-root) + (1-root)**2
    tail = sum((a*((t*inv_root)**i-t**i) for i,a in enumerate(coeffs,1)),zero)
    return shift_main + shift_root + tail


def recurrence(coeffs):
    return t*shifted(1, coeffs).exp()+(1-t*t)*shifted(2,coeffs).exp()-1


def solve():
    found = []
    for i in range(3,6):
        base = recurrence(found)
        require(all(x==0 for x in base[:i]), 'recurrence low degrees')
        slope = recurrence(found+[1])[i]-base[i]
        require(slope != 0, 'involution pivot')
        found.append(-base[i]/slope)
    require(recurrence(found)==zero, 'involution recurrence')
    return found


def upper_series(coeffs):
    # Through degree three in t each coefficient is polynomial in k
    # of degree <= 3. E[(K)_j] = 1 for Poisson(1).
    row = []
    falling = one
    for k in range(4):
        row.append(falling * (2*shifted(k,coeffs)).exp())
        falling *= 1-k*t*t
    mean = zero
    for j in range(4):
        mean += F(1,factorial(j))*row[0]
        row = [y-x for x,y in zip(row,row[1:])]
    return 1 + mean.log()  # 1 is log(sum 1/k!)


def unique(pairs):
    d = dict(pairs)
    require(len(d)==len(pairs), 'duplicate key')
    return d


def check(data):
    require(type(data) is dict and set(data)==
            set('stage_one split moments integral logI weights lower odds scaled residual'.split()),'fields')

    def match(key, values):
        require(data[key]==[str(F(v)) for v in values],key)

    # Direct shifted Gaussian binomial expansion by pairings.
    m = [sum(F(comb(i,2*j)*factorial(2*j),2**i*factorial(j))
             for j in range(i//2+1)) for i in range(10)]
    match('moments',m)
    # Evaluate the expectation of exp(t y^3/3 - t^2 y^4/4 + t^3 y^5/5)
    # by Newton interpolation in y (degree <= 9 through t^3).
    row = [(F(y**3,3)*t-F(y**4,4)*t**2+F(y**5,5)*t**3).exp() for y in range(10)]
    acc, basis = zero, [F(1)]
    for j in range(10):
        acc += row[0]*F(sum(u*v for u,v in zip(m,basis)),factorial(j))
        basis = [a-j*b for a,b in zip([0]+basis,basis+[0])]
        row = [y-x for x,y in zip(row,row[1:])]
    match('integral',acc[1:4])
    coeffs = solve()
    require(list(acc.log()[1:4]) == coeffs, 'integral versus recurrence')
    match('logI',coeffs)

    g = [shifted(k,coeffs)+F(k,2)*t for k in (0,1,2)]
    require(g[0]==zero and not any(g[1][:2]+g[2][:2]), 'low shifts')
    quad = F(1,2)*g[2]-g[1]
    lin = g[1]-quad
    match('weights',[lin[2],quad[2],lin[3],quad[3]])
    odds = t*t*(-t).exp()
    denom = 1+odds
    match('odds',denom.log()[2:])
    mu = (-t).exp()*(-denom.log()).exp()
    lower = 2*((lin+quad)*mu+quad*(1-t*t)*mu**2)
    match('lower',lower[:4])
    upper = upper_series(coeffs)
    require(upper[:4]==(Poly(denom.log()[2:])+lower)[:4], 'upper versus lower')
    ans = upper+2*Poly([-F(1,4)]+coeffs)
    original = 1 + t*t*(2*shifted(1,coeffs)).exp()
    local = 2*coeffs[1]+original.log()[4]
    match('stage_one',[local])
    match('split',[local-F(17,48),ans[2]-local])
    match('scaled',ans[:4])
    match('residual',[ans[2]-F(17,48)])
    print('PASS  scaled', *ans[:4], '  residual',ans[2]-F(17,48))


if __name__=='__main__':
    try:
        with open(sys.argv[1] if len(sys.argv)>1 else 'certificate.json') as f:
            check(json.load(f,object_pairs_hook=unique))
    except (ValueError,TypeError) as e:
        sys.exit('REJECT '+str(e))
