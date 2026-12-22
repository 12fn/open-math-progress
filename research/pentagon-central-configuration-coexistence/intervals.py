"""Closed intervals. Integers in units of 10^-32, no floating point."""
from math import isqrt
from fractions import Fraction

S = 10**32

def bounds(n, d):
    # Hull of n/d on the fixed grid, d positive
    return I(n*S//d, -((-n*S)//d))

def num(value):
    if isinstance(value, I):
        return value
    if type(value) is int:
        return I(value*S, value*S)
    assert isinstance(value, (str, Fraction))
    q = Fraction(value)
    return bounds(q.numerator, q.denominator)

def show(x):
    return ('-' if x < 0 else '') + ('%d.%032d' % divmod(abs(x), S)).rstrip('0').rstrip('.')

class I:
    __slots__ = 'l', 'u'

    def __init__(self, l, u):
        assert type(l) is int and type(u) is int and l <= u
        self.l, self.u = l, u

    def __repr__(self):
        return '['+show(self.l)+', '+show(self.u)+']'

    def __neg__(self):
        return I(-self.u, -self.l)

    def __add__(self, other):
        if type(other) is int:
            return I(self.l+S*other, self.u+S*other)
        return I(self.l+other.l, self.u+other.u)

    __radd__ = __add__

    def __sub__(self, other):
        if type(other) is int:
            return I(self.l-S*other, self.u-S*other)
        return I(self.l-other.u, self.u-other.l)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if type(other) is int:
            if other >= 0:
                return I(self.l*other, self.u*other)
            return I(self.u*other, self.l*other)
        a,b,c,d = self.l*other.l, self.l*other.u, self.u*other.l, self.u*other.u
        return I(min(a,b,c,d)//S, -((-max(a,b,c,d))//S))

    __rmul__ = __mul__

    def square(self):
        a,b = self.l**2, self.u**2
        return I(0 if self.zero() else min(a,b)//S, -((-max(a,b))//S))

    def sqrt(self):
        assert self.l >= 0
        return I(isqrt(self.l*S), isqrt(self.u*S)+1)

    def recip(self):
        assert self.l > 0
        return I(S*S//self.u, -((-S*S)//self.l))

    def __truediv__(self, other):
        return self*num(other).recip()

    def zero(self):
        return self.l <= 0 <= self.u

    def mag(self):
        return max(-self.l, self.u)

    def split(self):
        mid = (self.l+self.u)//2
        assert self.l < mid < self.u
        return I(self.l, mid), I(mid, self.u)
