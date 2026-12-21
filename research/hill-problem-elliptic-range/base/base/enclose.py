"""Uniform transfer, slope, curvature and direction checks. Integer bounds only."""
import sys
sys.dont_write_bytecode = True
from fractions import Fraction as Q
from base.check import Box, O, U, Z
from samples import SCALE, NODES, read_table, require


def constants():
    # Cauchy estimate in the complex height disk, then Rolle interpolation.
    lo, hi = Q(1,5), Q(64,100)
    require(lo < Q(min(NODES),2000) - Q(1,5) and
            hi > Q(max(NODES),2000) + Q(1,5), "height disk")
    require(2/hi-2*hi**2 > Q(3,2)**2 and 2/lo+hi**2 < Q(21,2), "D and g")
    require((Q(21,2)+9*hi**2)/4 < 4 and
            (4+2*hi)*Q(22,7)/3 < 6 and 4*3**6 < 3000, "transfer norm")
    require(list(NODES) == list(range(829,872,6)) and U % SCALE == 0, "grid")
    return [3000 * 5**16 * Q(21,1000)**(16-k) * m for k,m in enumerate((1,16,240))]


def fuzz(r):
    v = -((-r.numerator * U)//r.denominator)
    return Box(-v, v)


def interpolant(data, col):
    # Repeated-node Newton interpolation, divided differences in h.
    def sample(row, k):
        n = row[k]
        return Box((n-1)*U//SCALE, (n+1)*U//SCALE)
    nodes = [j for j in NODES for _ in range(2)]
    a = [sample(row,col) for row in data for _ in range(2)]
    coeff = [a[0]]
    for m in range(1,len(nodes)):
        nxt = []
        for i in range(len(a)-1):
            delta = nodes[i+m]-nodes[i]
            if delta:
                nxt.append((a[i+1]-a[i]).times(2000).div(delta))
            else:
                require(m == 1 and i % 2 == 0, "repeated node")
                nxt.append(sample(data[i//2],col+16))
        a = nxt
        coeff.append(a[0])
    # Convert Newton form to powers of h - 850/2000.
    poly = [coeff[-1]]
    for j,c in reversed(list(zip(nodes[:-1],coeff[:-1]))):
        shift = O.times(850-j).div(2000)
        poly = [v*shift + w for v,w in zip(poly+[Z], [c]+poly)]
    return poly


class Two:
    """Value and first two ordinary derivatives with respect to h."""
    def __init__(self,v,d=Z,dd=Z):
        self.v, self.d, self.dd = v, d, dd

    def __add__(a,b):
        return Two(a.v+b.v,a.d+b.d,a.dd+b.dd)

    def __neg__(a):
        return Two(-a.v,-a.d,-a.dd)

    def __sub__(a,b):
        return a+(-b)

    def __mul__(a,b):
        return Two(a.v*b.v, a.v*b.d+a.d*b.v, a.v*b.dd+(a.d*b.d).times(2)+a.dd*b.v)

    def half(a):
        return Two(a.v.div(2),a.d.div(2),a.dd.div(2))

    def root(a):
        v = a.v.root()
        d = (a.d*v.inv()).div(2)
        return Two(v, d, ((a.dd-(d*d).times(2))*v.inv()).div(2))


def evaluate(poly, x, error):
    v,d,dd = poly[-1],Z,Z
    for c in reversed(poly[:-1]):
        v,d,dd = c+x*v, v+x*d, d.times(2)+x*dd
    return Two(v+error[0],d+error[1],dd+error[2])


def returns(F):
    def product(A,B):
        return [[-sum((x*y for x,y in zip(row,col)),Two(Z))
                 for col in zip(*B)] for row in A]
    R = [1,-1,-1,1]
    J = [1,1,-1,-1]
    # G = R (-J0 F^T J0) R
    G = [[(F[j^2][i^2] if R[i]*R[j]*J[i]*J[j] == 1 else -F[j^2][i^2])
          for j in range(4)] for i in range(4)]
    return product(G,F), product(F,G)


def spectral(M):
    a,b,c,d = M[0][0],M[0][3],M[3][0],M[3][3]
    r = ((a-d)*(a-d)+Two(O.times(4))*b*c).root()
    return (a+d-r).half(), (a+d+r).half()


def bounds(data, cells=420):
    error = list(map(fuzz,constants()))
    poly = [interpolant(data,col) for col in range(16)]
    intervals = {}

    def record(label, x):
        require(x.l <= x.u, label)
        y = intervals.get(label,x)
        intervals[label] = Box(min(x.l,y.l),max(x.u,y.u))

    require(cells > 0, "cells")
    for i in range(cells):
        lo = -21*cells+42*i
        x = Box(lo*U,(lo+42)*U).div(2000*cells)
        F = [[evaluate(poly[4*a+b], x, error) for b in range(4)] for a in range(4)]
        M,N = returns(F)
        s,t = spectral(M)
        record("sigma",s.v)
        record("tau",t.v)
        record("sigma_h",s.d)
        record("tau_h",t.d)
        if i == 0:
            record("left",s.v)
        if i == cells-1:
            record("right",s.v)
        A, B = O-s.v*s.v, O-t.v*t.v
        ratio = (-t.d)*(-s.d).inv()*(A*B.inv()).root()
        # logarithmic derivative of dy/dx
        logd = (-t.dd)*(-t.d).inv() - (-s.dd)*(-s.d).inv() - s.v*s.d*A.inv() + t.v*t.d*B.inv()
        record("dy/dx",ratio)
        record("d2y/dx2",ratio*logd*Box(42*U,44*U).div(7)*A.root()*(-s.d).inv())
        for name,D in (("M",M),("N",N)):
            for j in range(2):
                e = D[j][3-j].v
                inv = -(-e).inv() if j == 0 else e.inv()
                record(name+str(j), (s.v-D[j][j].v)*inv)
    return intervals


def report(boxes):
    for name,x in boxes.items():
        print(name, x.l*10**6//U, -(-x.u*10**6//U), "in millionths")


def cosine_check():
    # Machin identity, alternating series through orders 9/11.
    def arc(x,n):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n+1))
    a,b = Q(1,5),Q(1,239)
    lo,hi = Q(314159,100000),Q(314160,100000)
    require(3 < lo < 16*arc(a,5)-4*arc(b,4) and
            16*arc(a,4)-4*arc(b,5) < hi < Q(22,7), "pi")
    u,v = 2*hi*Q(6904,10**5),2*lo*Q(6905,10**5)
    require(0 < u < v < 1, "angle order")
    require(1-u**2/2+u**4/24-u**6/720 > Q(907372,10**6), "left cosine")
    require(1-v**2/2+v**4/24-v**6/720+v**8/40320 < Q(907370,10**6), "right cosine")


def center(data):
    error = list(map(fuzz,constants()))
    poly = [interpolant(data,col) for col in range(16)]
    def at(x):
        F = [[evaluate(poly[4*i+j],x,error) for j in range(4)] for i in range(4)]
        return spectral(returns(F)[0])
    l,r = 3432*U//10**7,3433*U//10**7
    root = O.div(2).root()
    require(at(Box(l,l))[0].v.l > root.u and at(Box(r,r))[0].v.u < root.l,
            "center crossing")
    s,t = at(Box(l,r))
    ratio = (-t.d)*(-s.d).inv()*((O-s.v*s.v)*(O-t.v*t.v).inv()).root()
    require(t.v.inside(907370*U//10**6,907372*U//10**6), "center tau")
    require(ratio.inside(258*U//1000,259*U//1000), "center slope")
    cosine_check()


def certify(data):
    boxes = bounds(data)
    report(boxes)
    limits = {
        "sigma": (680,740), "tau": (900,920),
        "sigma_h": (-2600,-2200), "tau_h": (-380,-350),
        "left": (731,740), "right": (680,683),
        "dy/dx": (239,279), "d2y/dx2": (-3600,-2800),
        "M0": (2100,2300), "M1": (-3400,-3200),
        "N0": (1200,1400), "N1": (-2000,-1900)
    }
    for key,(l,r) in limits.items():
        require(boxes[key].inside(l*U//1000,r*U//1000),key)
    center(data)
    print("PASS uniform interval and center")


if __name__ == "__main__":
    certify(read_table())
