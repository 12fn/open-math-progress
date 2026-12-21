"""Proof checker I. Rational half-angle, analytic disk bounds. Python stdlib only."""
import sys
from math import isqrt
from fractions import Fraction

def require(test, message):
    if not test:
        raise ValueError(message)

# Closed intervals in units 1/U
U = 10**53
class Box:
    __slots__ = ('l','u')
    def __init__(self,l,u):
        self.l,self.u=l,u
    def __add__(a,b):
        return Box(a.l+b.l,a.u+b.u)
    def __neg__(a):
        return Box(-a.u,-a.l)
    def __sub__(a,b):
        return Box(a.l-b.u,a.u-b.l)
    def __mul__(a,b):
        v=(a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u)
        return Box(min(v)//U,-(-max(v)//U))
    def times(a,n):
        return Box(a.l*n,a.u*n) if n>=0 else Box(a.u*n,a.l*n)
    def div(a,n):
        require(n>0,"divisor")
        return Box(a.l//n,-(-a.u//n))
    def inv(a):
        require(a.l>0,"inverse")
        return Box(U*U//a.u,-(-U*U//a.l))
    def root(a):
        require(a.l>0,"root")
        return Box(isqrt(a.l*U),isqrt(a.u*U)+1)
    def inside(a,lo,hi):
        return lo < a.l <= a.u < hi
    def __repr__(a):
        return "[%s, %s] / 10^53"%(a.l,a.u)
Z,O=Box(0,0),Box(U,U)

# Dual intervals, derivative with respect to h
class Jet:
    __slots__ = ('v','d')
    def __init__(self,v,d=Z):
        self.v,self.d=v,d
    def __add__(a,b):
        return Jet(a.v+b.v,a.d+b.d)
    def __neg__(a):
        return Jet(-a.v,-a.d)
    def __sub__(a,b):
        return Jet(a.v-b.v,a.d-b.d)
    def __mul__(a,b):
        return Jet(a.v*b.v,a.v*b.d+a.d*b.v)
    def times(a,k):
        return Jet(a.v.times(k),a.d.times(k))
    def div(a,k):
        return Jet(a.v.div(k),a.d.div(k))
    def inv(a):
        v=a.v.inv()
        return Jet(v,-a.d*v*v)
    def root(a):
        r=a.v.root()
        return Jet(r,(a.d*r.inv()).div(2))

zero,one=Jet(Z),Jet(O)
N,K=32,32

def disk_estimates():
    # Scalar inequalities from proof.md, section 7.1. All inputs are exact.
    lo,hi=Fraction(425,1000),Fraction(426,1000)
    dmin,nmax=Fraction(7,8),Fraction(9,8)
    p,z,Dmin=Fraction(166,100),Fraction(71,100),Fraction(19,10)
    require((nmax/dmin)**2 < p and hi*p < z, "complex height")
    require(2/hi-hi**2*(p+p**2) > Dmin**2, "complex phase speed")
    require(2/lo-lo**2 < Fraction(453,100) and 2/lo**2+2*hi < 12, "Jacobi bounds")
    require(2/lo**2+2*hi*(p+p**2) < 15, "phase derivative")
    factor=2/(dmin*Dmin)
    require(factor*(2*z+Fraction(453,100)+9*z*z)<14, "row sum")
    require(factor*(2*p+12+18*z*p)+14*15/(2*Dmin**2)<100, "derivative row sum")
    require(3**4*(16+100*4//4) < 65536 and N==32 and K==32, "tail constants")

def coeffs(t,h,g):
    # d = 1+t^2, n = 1-t^2, P = (2/h)d^4 + h^2(n^2 d^2 + n^4)
    # Q = d^6 P. H/sqrt(Q) is the system matrix, rows sparse.
    d=[one+t*t,t.times(2),one]
    n=[one-t*t,-t.times(2),-one]
    def poly(a,b):
        p=[zero]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                p[i+j]=p[i+j]+x*y
        return p
    d2,n2=poly(d,d),poly(n,n)
    e,f,l=poly(d2,d2),poly(n2,d2),poly(n2,n2)
    P=[(g+h*h)*x+h*h*(y+z) for x,y,z in zip(e,f,l)]
    Q=poly(poly(e,d2),P)
    # 2 Q S' + Q' S = 0
    S=[Q[0].root().inv()]
    inv=Q[0].inv()
    for k in range(1,K):
        a=sum(((Q[j]*S[k-j]).times(j-2*k) for j in range(1,min(k+1,len(Q)))),zero)
        S.append((inv*a).div(2*k))
    H=[[x.times(2) for x in e],[(h*y).times(4) for y in f],
       [(h*h*z).times(18)-(g*x).times(2) for x,z in zip(e,l)],
       [-(h*h*z).times(6)-(g*x).times(2) for x,z in zip(e,l)]]
    return [[sum((v[j]*S[k-j] for j in range(min(k+1,len(v)))),zero)
             for v in H] for k in range(K)]

def step(F,G):
    # F stored column-major within each Taylor order
    for x in F:
        require(x.v.inside(-4*U,4*U) and x.d.inside(-16*U,16*U),"start bound")
    T=[F]
    for k in range(K):
        a=[zero]*16
        for j in range(k+1):
            s,r,u,v=G[j]
            L=T[k-j]
            for i in range(0,16,4):
                x,y,c,d=L[i:i+4]
                a[i]=a[i]+s*c+r*y
                a[i+1]=a[i+1]+s*d-r*x
                a[i+2]=a[i+2]+u*x+r*d
                a[i+3]=a[i+3]+v*y-r*c
        T.append([x.div(k+1) for x in a])
    # Cauchy bound 2^16 on disk radius 1/4, geometric tail.
    b=O.times(65536*N).div((N-4)*(N//4)**(K+1)).u
    err=Jet(Box(-b,b),Box(-b,b))
    out=T[-1]
    for a in reversed(T[:-1]):
        out=[x+y.div(N) for x,y in zip(a,out)]
    return [x+err for x in out]

def solve(h):
    g=h.inv().times(2)-h*h
    a=[one if i%5==0 else zero for i in range(16)]
    for i in range(N):
        G=coeffs(one.times(i).div(N),h,g)
        a=step(a,G)
    return [[a[j*4+i] for j in range(4)] for i in range(4)]

def mul(A,B):
    return [[sum((x*y for x,y in zip(a,b)),zero) for b in zip(*B)] for a in A]
def rev(A):
    r=[1,-1,-1,1]
    return [[A[i][j].times(r[i]*r[j]) for j in range(4)] for i in range(4)]
def returns(F):
    # F^{-1} = -J F^T J. XOR with 2 swaps the two 2-vector blocks.
    B=[[F[j^2][i^2].times(1 if i//2==j//2 else -1) for j in range(4)] for i in range(4)]
    return [[[-x for x in row] for row in A] for A in (mul(rev(B),F),mul(F,rev(B)))]

def indices(A):
    a,b,c,d=A[0][0],A[0][3],A[3][0],A[3][3]
    delta=((a-d)*(a-d)+(b*c).times(4)).root()
    return (a+d-delta).div(2),(a+d+delta).div(2)

def check(path):
    disk_estimates()
    with open(path) as f:
        data=list(map(int,f.read().split()))
    require(len(data)==34,"size")
    lo,hi=data[:2]
    require(4253432181040<lo<hi<4253432181046,"height")
    H=Box(lo*(U//10**13),hi*(U//10**13))
    h=Jet(H,O)
    g=h.inv().times(2)-h*h
    require(g.v.inside(45211682274*(U//10**10),45211682275*(U//10**10)),"gamma")
    F=solve(h)
    for k in range(32):
        x=F[(k//4)%4][k%4]
        w=x.v if k<16 else x.d
        n=data[k+2]
        require(w.inside((n-1)*(U//100000),(n+1)*(U//100000)),f"transfer index {k}: {w}")
    M,L=returns(F)
    s,t=indices(M)
    require(s.v.inside(70*U//100,71*U//100) and t.v.inside(90736*U//100000,90738*U//100000),"indices")
    slope=-s.d*(-g.d).inv()
    require(slope.inside(1994*U//10000,1996*U//10000),"crossing")
    print("Gamma, S2, dS1/dGamma",g.v,t.v,slope)
    for i,A in enumerate([M,L]):
        for j in (0,1):
            e=A[j][3-j].v
            require(e.u<0 if j==0 else e.l>0,"off diagonal")
            w=((s.v-A[j][j].v)*(-e).inv().times(-1) if j==0
               else (s.v-A[j][j].v)*e.inv())
            low=[223,-329,131,-196][2*i+j]
            require(w.inside(low*U//100,(low+1)*U//100),"eigenvector")
            print("slope",i,j,w)
    # Evaluate at midpoint and use mean value bounds to bracket.
    mid=(H.l+H.u)//2
    A=returns(solve(Jet(Box(mid,mid),O)))[0]
    gap=indices(A)[0].v-O.div(2).root()
    for x,sgn in [(H.l,1),(H.u,-1)]:
        value=gap+s.d*Box(x-mid,x-mid)
        require(value.times(sgn).l>0,"bracket")
        print("end gap",value)
    print("PASS (half angle)")

if __name__=="__main__":
    check(sys.argv[1] if len(sys.argv)>1 else "certificate.txt")
