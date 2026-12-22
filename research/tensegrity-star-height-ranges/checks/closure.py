"""Finite-displacement interval checks. Integer endpoints in units of 10^-40."""
from math import isqrt

D = 10**40


class I:
    def __init__(self, a, b=None):
        if b is None:
            if isinstance(a,I):
                self.lo,self.hi = a.lo,a.hi
            else:
                assert type(a)==int
                self.lo,self.hi = a*D,a*D
        else:
            assert type(a)==type(b)==int and a<=b
            self.lo,self.hi = a,b

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __add__(self,q):
        q=I(q)
        return I(self.lo+q.lo,self.hi+q.hi)

    __radd__ = __add__

    def __sub__(self,q):
        return self+(-q)

    def __rsub__(self,q):
        return q+(-self)

    def __mul__(self,q):
        q=I(q)
        p=[a*b for a in (self.lo,self.hi) for b in (q.lo,q.hi)]
        return I(min(p)//D,-((-max(p))//D))

    __rmul__ = __mul__

    def __truediv__(self,q):
        q=I(q)
        assert q.lo>0
        return self*I(D*D//q.hi,-((-D*D)//q.lo))

    def sqrt(self):
        assert self.lo>0
        return I(isqrt(self.lo*D),isqrt(self.hi*D)+1)


def times(a,b):
    x,y=a
    v,w=b
    return (x*v-y*w,x*w+y*v)


def finite(n,v):
    # sin(phi) and b from the half-angle identities.
    a,b = {(4,1):(I(1)/2,I(1)),
           (5,1):((5-I(5).sqrt())/8,(5+I(5).sqrt())/8),
           (6,1):(I(1)/4,I(1)),
           (8,1):((2-I(2).sqrt())/4,I(1)),
           (8,3):((2+I(2).sqrt())/4,I(1))}[n,v]
    s,d = a.sqrt(),1-a
    H0 = (d*((1+b*(b/a-1)).sqrt()-1)/b).sqrt()
    t = I(1)/100
    for crit in [True,False]:
        H = H0 if crit else H0/2
        x = s*H*H/d
        M = (b+(1-b)*x*x).sqrt()
        # Traverse in the order i, i+v, ... . The phase step is exp(i theta).
        step = (1-2*b,2*(b*(1-b)).sqrt()) if n==5 else (I(-1),I(0))
        # For n=5 theta=4*pi/5, the forward sine is positive.
        phase = (((1+x)*step[0]-(1-x))/(2*M),-(1+x)*step[1]/(2*M))
        X,Y = [],[]
        r = I(1),I(1)
        for j in range(n):
            X.append(t*r[0])
            Y.append(t*times(r,phase)[0])
            r = times(r,step)
        def product(h):
            # Reconstruct the rotation from the two squared distances.
            prod = I(1),I(0)
            for j in range(n):
                for k,C,w in [(j,-s,-1),((j+1)%n,s,1)]:
                    r2 = 1-(X[j]-h)*(X[j]-h)
                    q2 = 1-(Y[k]+h)*(Y[k]+h)
                    height = H+X[j]-Y[k]
                    wanted = 2-2*C+H*H
                    assert r2.lo>0 and q2.lo>0
                    co = (r2+q2+height*height-wanted)/(2*r2.sqrt()*q2.sqrt())
                    prod = times(prod,(co,w*(1-co*co).sqrt()))
            return prod
        # For each interval h in [-t/10,0] at critical or [0,3t] below,
        # check the real part stays positive and the imaginary part crosses.
        # Subdivide to control interval overestimation.
        left = -t/10 if crit else I(0)
        right = I(0) if crit else 3*t
        mid = -H*(2+s*x)*t*t/(d*(1-x*x)) if crit else left
        assert (not crit or left.hi<mid.lo) and mid.hi<right.lo
        for j in range(16):
            lo = left.lo+(right.hi-left.lo)*j//16
            hi = left.lo+(right.hi-left.lo)*(j+1)//16
            assert product(I(lo,hi))[0].lo>0
        assert product(mid)[1].lo>0 and product(right)[1].hi<0
        if crit:
            assert product(left)[1].hi<0


if __name__=='__main__':
    for n,v in [(4,1),(5,1),(6,1),(8,1),(8,3)]:
        finite(n,v)
    print('OK  5 critical and 5 subcritical finite-displacement interval checks')

