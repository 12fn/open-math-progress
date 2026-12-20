"""Standalone verification B. Input is just a point. No code or matrix from A."""
from fractions import Fraction
from math import isqrt
import sys

unit = 10**50
radius = unit//10**20

def check(ok, why):
    if not ok:
        raise ValueError(why)

class Box:
    """[l/unit,h/unit]. Constructor takes a scaled integer or two."""
    def __init__(self, l, h=None):
        self.l, self.h = l, l if h is None else h
        check(self.l <= self.h, 'empty interval')

    def __add__(self, y):
        return Box(self.l+y.l, self.h+y.h)

    def __neg__(self):
        return Box(-self.h, -self.l)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        z = [a*b for a in (self.l,self.h) for b in (y.l,y.h)]
        return Box(min(z)//unit, -(-max(z)//unit))

    def root(self):
        check(self.l>0, 'nonpositive squared length')
        return Box(isqrt(self.l*unit), isqrt(self.h*unit)+1)

    def inv(self):
        check(self.l>0, 'zero divisor')
        return Box(unit**2//self.h, -(-unit**2//self.l))

    def mag(self):
        return max(abs(self.l),abs(self.h))

zero, one = Box(0), Box(unit)
dim = range(13)

class Jet:
    """Value and all 13 first partials, evaluated on intervals."""
    def __init__(self, x, d):
        self.x, self.d = x, d
    def __add__(self, y):
        return Jet(self.x+y.x, [a+b for a,b in zip(self.d,y.d)])
    def __neg__(self):
        return Jet(-self.x, [-a for a in self.d])
    def __sub__(self, y):
        return self + (-y)
    def __mul__(self, y):
        return Jet(self.x*y.x, [a*y.x+self.x*b for a,b in zip(self.d,y.d)])
    def root(self):
        z = self.x.root()
        m = (z+z).inv()
        return Jet(z, [a*m for a in self.d])
    def inv(self):
        z = self.x.inv()
        return Jet(z, [-a*z*z for a in self.d])

def evaluate(p, width):
    w = [Jet(Box(c-width,c+width), [one if i==j else zero for j in dim])
         for i,c in enumerate(p)]
    w.insert(1,Jet(zero,[zero]*13))
    points = list(zip(w[::2],w[1::2]))
    points.extend([(-a,-b) for a,b in points])
    if width:
        r = [(x*x+y*y).x for x,y in points[:7]]
        for i,z in enumerate(r):
            check(z.l>0 and all(z.l>t.h or z.h<t.l for t in r[:i]), 'radii')
        check(all(w[i].x.l>0 for i in [0,2,3]), 'axes')
    equations = []
    for i,(x,y) in enumerate(points[:7]):
        a,b = -x,-y
        for j,(s,t) in enumerate(points):
            if i!=j:
                dx,dy = x-s,y-t
                q = dx*dx+dy*dy
                weight = (q*q.root()).inv()
                a,b = a+dx*weight,b+dy*weight
        equations.append(a)
        if i:
            equations.append(b)
    return equations

def invert(jac):
    # Construct a preconditioner with rational row reduction at the midpoint.
    a = [[Fraction(z.l+z.h,2*unit) for z in row]+
         [Fraction(i==k) for k in dim] for i,row in enumerate(jac)]
    for i in dim:
        t = next(k for k in range(i,13) if a[k][i])
        a[i],a[t] = a[t],a[i]
        a[i] = [z/a[i][i] for z in a[i]]
        for k in dim:
            if i!=k:
                a[k] = [z-a[k][i]*y for z,y in zip(a[k],a[i])]
    return [[Box(round(z*unit)) for z in row[13:]] for row in a]

def verify(p):
    check(len(p)==13, 'point length')
    f = [e.x for e in evaluate(p,0)]
    jac = [e.d for e in evaluate(p,radius)]
    columns = list(zip(*jac))
    def dot(a,b):
        return sum((x*y for x,y in zip(a,b)), zero)
    for i,row in enumerate(invert(jac)):
        move = dot(row,f).mag()
        norm = sum(((one if i==j else zero)-dot(row,col)).mag()
                   for j,col in enumerate(columns))
        check(4*norm<unit and 4*move<radius, 'Newton bounds')
    print('B PASS. 13-dimensional slice, derivative norm < 1/4, move < radius/4.')

if __name__ == '__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'point.txt') as stream:
        verify([int(x)*10**10 for x in stream.read().split()])
