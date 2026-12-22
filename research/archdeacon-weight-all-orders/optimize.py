"""Rational interval certificate for the supplementary optimization theorem."""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from itertools import permutations, product
from certify import profile, quads

class I:
    def __init__(self, x, y=None):
        self.lo,self.hi=F(x), F(x if y is None else y)
        assert self.lo<=self.hi
    def __add__(self,x):
        x=box(x)
        return I(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return x+(-self)
    def __mul__(self,x):
        x=box(x)
        t=[a*b for a in [self.lo,self.hi] for b in [x.lo,x.hi]]
        return I(min(t),max(t))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=box(x)
        assert x.lo*x.hi>0
        return self*I(1/x.hi,1/x.lo)
    def __repr__(self):
        return '[%.13f, %.13f]'%(float(self.lo),float(self.hi))

def box(v):return v if isinstance(v,I) else I(v)
def sqrt(x):
    scale=10**28
    assert x.lo>=0
    def s(v): return isqrt(v.numerator*scale**2//v.denominator)
    return I(F(s(x.lo),scale),F(s(x.hi)+1,scale))

def det(A):
    @lru_cache(None)
    def rec(cols):
        if not cols:return I(1)
        row=A[len(A)-len(cols)]
        return sum(((-1)**i*row[j]*rec(cols[:i]+cols[i+1:])
                    for i,j in enumerate(cols) if row[j]!=0),I(0))
    return rec(tuple(range(len(A))))

def params(x):
    A,B,C,D=15-33*x,7+47*x,11+7*x,7-5*x
    return sqrt(A*B)-sqrt(C*D)-4+14*x, sqrt(B/A), sqrt(D/C), (sqrt(A*B)-2+7*x)/13

def main():
    lo,hi=F('0.083405145662684'),F('0.083405145662685')
    assert params(I(lo))[0].hi<0<params(I(hi))[0].lo
    for _ in range(24):
        mid=(lo+hi)/2
        val=params(I(mid))[0]
        if val.hi<0:lo=mid
        else:
            assert val.lo>0
            hi=mid
    x=I(lo,hi)
    _,a,b,y=params(x)
    print('a,b,y',a,b,y)
    K=[((10,4,10,8),(1,0,0,2,1,0,0,2)),
       ((10,8,4,10),(0,0,1,0,0,0,1,0)),
       ((10,16,15,11),(1,0,0,-1,1,0,0,-1)),
       ((10,10,12,12),(0,1,0,0,0,1,0,0)),
       ((12,10,16,10),(0,0,1,0,0,0,-1,0)),
       ((12,12,12,12),(0,1,0,0,0,-1,0,0)),
       ((12,10,9,9),(1,0,0,-1,-1,0,0,1))]
    def row(u,V,D):
        return list(V)+[a*a*D[0]-a*D[1]+D[2], b*b*D[4]+b*D[5]+D[6], D[3], -2*u]
    A=[[1]*4+[0]*4]+[row(2,V,D) for V,D in K]
    z=det(A)
    assert -3892 < z.lo <= z.hi < -3891
    print('det',z)
    p=[det([r[:j]+[int(i==0)]+r[j+1:] for i,r in enumerate(A)])/z for j in range(8)]
    print('solution',p)
    assert all(t.lo>0 for t in p)
    choices=[[(Q[0],)+P for P in permutations(Q[1:])] for Q in quads]
    P={profile(R) for R in product(*choices)}
    sharp={(2,V,D) for V,D in K}
    assert sharp<=P and (0,(0,)*4,(0,)*8) in P and len(P)==40
    other=P-sharp-{(0,(0,)*4,(0,)*8)}
    slack=min((-sum(v*r for v,r in zip(p,row(*q)))).lo for q in other)
    assert slack>F(1,10)
    print("other profiles",len(other),"slack > 1/10")
    diag=p[4]*(3*a*a+1)+p[5]*(3*b*b+1)+6*p[6]
    correction=4*p[7]-diag/4-(12*p[0]+6*p[2]+9*p[3])/2
    print('finite correction',correction)
    assert F('2.74621001900')<p[7].lo<=p[7].hi<F('2.74621001901')
    assert correction.lo>F('4.09')
    # Verify the coefficients in the lower-bound distribution.
    for X,Y,t in [(0,0,1),(1,0,0),(0,1,0)]:
        weights=[5*t-11*X,7*t+21*X,8*t-2*X,4*t-14*X,26*X,26*Y,2*t-20*X]
        assert sum(weights)==26*(t+Y)
        S=[sum(w*row[i] for w,(V,D) in zip(weights,K) for row in [V+D]) for i in range(12)]
        assert S[:4]==[10*sum(weights)+2*(6*X+26*Y+2*t)]*4
        assert S[4:]==[15*t-33*X,4*t-14*X+26*Y,7*t+47*X,0,
                       11*t+7*X,4*t-14*X-26*Y,7*t-5*X,4*t-40*X]
    print('optimization certificate OK')

if __name__=='__main__':main()
