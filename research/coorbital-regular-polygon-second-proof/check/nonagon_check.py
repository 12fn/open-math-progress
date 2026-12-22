"""Second check of the n = 9 part of paths.txt, with rational intervals (Python 3.10+). Run it in this folder."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from constants import lo,hi,check

class I:
    def __init__(self,x,y=None):
        self.l=Q(x)
        self.r=Q(y if y is not None else x)
        check(self.l<=self.r)
    def __add__(self,b):
        b=box(b)
        return I(self.l+b.l,self.r+b.r)
    __radd__=__add__
    def __neg__(self):
        return I(-self.r,-self.l)
    def __sub__(self,b):
        return self+-box(b)
    def __mul__(self,b):
        b=box(b)
        v=[x*y for x in [self.l,self.r] for y in [b.l,b.r]]
        return I(min(v),max(v))
    __rmul__=__mul__
    def inv(self):
        check(self.l>0)
        return I(1/self.r,1/self.l)
    def bound(self):
        return max(abs(self.l),abs(self.r))
    def wide(self):
        d=10**17
        return I(Q(self.l*d//1,d),Q(self.r*d//1+1,d))

def box(x):
    return x if isinstance(x,I) else I(x)

# Taylor up to degree 32 on the whole half-angle interval [0,pi].
# Evaluate at the lower endpoint, using Lipschitz 1 for the width.
@lru_cache(None)
def value(a,b):
    x=a/2
    err=(b-a)/2+x**33/factorial(33)
    def trig(i):
        v=sum((-1)**(j//2)*x**j/factorial(j) for j in range(i,33,2))
        return I(v-err,v+err).wide()
    s,c=trig(1),trig(0)
    v=s.inv()
    h=c*v*v*Q(1,4)-2*s*c
    hp=Q(1,8)*v-Q(1,4)*v*v*v+s*s-c*c
    return h.wide(),hp.wide(),s.l

def row(m,k):
    d=m[k]
    out=[(2,d)]
    for i in range(1,k):
        u=m[abs(2*i-k)]
        out.append((2,(d+(u if 2*i>k else -u))*Q(1,2)))
    e=[x-d for x in m[k:]]
    w=[]
    for i in range(1,len(e)):
        w.append(e[(i+1)//2] if i%2 else e[i]-e[i//2])
        if all(x.l==x.r for x in m):
            check(sum(x.r for x in w)<=sum(x.l for x in e[i:0:-2]))
    for x in w:
        out.extend([(1,d+x),(-1,x)])
    return out

def replay(m,p,k,first):
    f,g,u,v=I(0),I(0),I(0),I(0)
    M=0
    for (c,x),(d,y) in zip(row(m,k),row(p,k),strict=True):
        check(c==d and min(x.l,y.l)>0 and max(x.r,y.r)<2*lo)
        a,da,s=value(x.l,x.r)
        b,db,t=value(y.l,y.r)
        f=f+c*a
        g=g+c*b
        u=u+c*da*(y-x)
        v=v+c*db*(y-x)
        M+=3*abs(c)*(y-x).bound()**4/min(s,t)**6
    if first:
        check(f.l<=0<=f.r)
        f=I(0)
    else:
        check(f.l>0)
    check(g.l>0 and min((3*f+u).l,(3*g-v).l)>M/96)

with open("paths.txt") as stream:
    n,count=map(int,stream.readline().split())
    check(n==9)
    m=[I(lo,hi)*Q(2*i,n) for i in range(n)]
    for step in range(count):
        p=[I(0)]+[I(Q(int(x),2**50)) for x in stream.readline().split()]
        check(len(p)==n and p[-1].r<2*lo and all(x.l<y.l for x,y in zip(p,p[1:])))
        for k in range(1,n):
            replay(m,p,k,step==0)
        m=p
    check(m[-1].r<1)
    for k in range(1,n):
        check(sum(c/x.l**2 for c,x in row(m,k))>4*k+2*n*m[k].r)
print("PASS nonagon certificate with Fraction intervals")
