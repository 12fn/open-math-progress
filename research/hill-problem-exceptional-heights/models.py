"""Integer interval polynomial models on [-1,1]. See proof.md."""
from math import comb,isqrt,prod
from nodes import Q,slabs,rows,xs,sample
from functools import lru_cache

bits=320
S=1<<bits
def up(n,d): return -((-n)//d)
def bound(v): return up(v.numerator*S,v.denominator)
class B:
    __slots__='l','h'
    def __init__(self,l,h):
        assert l<=h
        self.l=l;self.h=h
    def norm(self):return max(-self.l,self.h)
    def sign(self):return int(self.l>0)-int(self.h<0)
    def __add__(a,b):return B(a.l+b.l,a.h+b.h)
    def __neg__(a):return B(-a.h,-a.l)
    def __sub__(a,b):return B(a.l-b.h,a.h-b.l)
    def __mul__(a,b):
        if type(b) is int:return B(a.l*b,a.h*b) if b>=0 else B(a.h*b,a.l*b)
        t=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return B(min(t)>>bits,-((-max(t))>>bits))
    def inv(a):
        assert a.sign()
        return B(S*S//a.h,up(S*S,a.l))
    def div(a,k):
        assert k>0
        return B(a.l//k,up(a.h,k))
    def root(a):
        return B(isqrt(a.l*S),isqrt(a.h*S)+1)
    def __repr__(a):
        scale=10**12
        def show(n):
            j,k=divmod(abs(n),scale)
            return ('-' if n<0 else '')+str(j)+'.'+str(k).zfill(12)
        return '['+show(a.l*scale//S)+','+show(up(a.h*scale,S))+']'
def fuzz(n):return B(-n,n)
def box(x):return B(-bound(-x),bound(x))
Z,O=box(0),box(1)
def read(i):
    with open(f'data/{i:02}.txt') as f:
        ans=[]
        for a in list(rows())[i]:
            line=f.readline()
            assert line.startswith(sample(a)+' ')
            steps,*v=map(int,line.split()[4:])
            assert len(v)==32 and steps>0
            ans.append([B(m-r,m+r) for m,r in zip(v[::2],v[1::2])])
        assert not f.read()
        return ans

def horner(cs,x):
    v=cs[-1]
    for a in reversed(cs[:-1]):v=v*x+a
    return v
def conv(a,b):
    lo=[0]*(len(a)+len(b)-1);hi=lo.copy()
    for i,x in enumerate(a):
        if x.l==x.h==0:continue
        for j,y in enumerate(b):
            t=x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h
            lo[i+j]+=min(t)
            hi[i+j]+=max(t)
    return [B(l>>bits,-((-h)>>bits)) for l,h in zip(lo,hi)]
def deriv(p):return [x*j for j,x in enumerate(p) if j] or [Z]
def fall(n,k):return prod(range(n-k+1,n+1))
class P:
    # coefficients 0..d-1, folded tail in slot d; additional errors in derivatives 0..k
    __slots__='c','e','d','k'
    def __init__(self,c,e,d):
        self.k=len(e)-1
        assert self.k>=0 and d>self.k
        if len(c)>d:
            if len(c)>d+1:
                c=c[:d]+[fuzz(up(sum(v.norm()*fall(j,self.k) for j,v in enumerate(c[d:],d)),fall(d,self.k)))]
        self.c=c;self.d=d;self.e=e
    def const(self,n):return P([box(n)],[0]*len(self.e),self.d)
    def __add__(a,b):
        if not isinstance(b,P):b=a.const(b)
        x,y=a.c,b.c
        c=[u+v for u,v in zip(x,y)]+(x[len(y):] or y[len(x):])
        return P(c,[i+j for i,j in zip(a.e,b.e)],min(a.d,b.d))
    def __neg__(a):return P([-v for v in a.c],a.e,a.d)
    def __sub__(a,b):return a+(-b)
    def norms(a,k):return [sum(x.norm()*fall(j,r) for j,x in enumerate(a.c) if j>=r) for r in range(k+1)]
    def __mul__(a,b):
        if type(b) is int:return P([x*b for x in a.c],[v*abs(b) for v in a.e],a.d)
        k=min(a.k,b.k)
        if any(a.e) or any(b.e):
            u,v=a.norms(k),b.norms(k)
            e=[up(sum(comb(r,j)*(a.e[j]*(v[r-j]+b.e[r-j])+u[j]*b.e[r-j]) for j in range(r+1)),S) for r in range(k+1)]
        else:e=[0]*(k+1)
        return P(conv(a.c,b.c),e,min(a.d,b.d))
    def diff(a):return P(deriv(a.c),a.e[1:],a.d-1)
    def value(a,x):return horner(a.c,x)+fuzz(a.e[0])
    def strip(a,n):
        assert not any(a.e) and all(t.sign()==0 for t in a.c[:n])
        # shifting folded tails requires a larger weight after division
        c=a.c[n:]
        if len(a.c)==a.d+1:
            c[-1]=fuzz(up(c[-1].norm()*fall(a.d,a.k),fall(a.d-n,a.k)))
        return P(c,a.e,a.d-n)

@lru_cache(None)
def omega(n):
    u=xs(n)
    assert len(set(u))==n and all(abs(a)<1 and a==-b for a,b in zip(u,u[::-1]))
    # exact rational upper bound on real sup by cell products
    v=[a*a for a in u[:n//2]]
    m=512
    sup=max(prod(max(abs(Q(i,m)-a),abs(Q(i+1,m)-a)) for a in v) for i in range(m))
    # power coefficients and Lagrange basis
    w=[O]
    for a in v:w=conv(w,[box(-a),Z,O])
    basis=[]
    for a in u:
        q=[O];y=box(a)
        for b in w[-2:0:-1]:q.append(y*q[-1]+b)
        den=box(prod(a-b for b in u if b!=a))
        t=den.inv()
        basis.append([b*t for b in q[::-1]])
    return sup,v,basis

def interpolate(i):
    mode,l,h,n,k=list(slabs())[i]
    data=read(i)
    mid=(l+h)/2;half=(h-l)/2
    sup,v,basis=omega(n)
    if i==0:
        R=Q(5); M=3**22
    elif mode==0:
        R=Q(3); M=3**37
    else:
        R=Q(11,4);M=20*3**9*2**((i-4+1)//2)
        assert (M//(20*3**9))**2*l>=1
    C=M*R/prod(R*R-a for a in v)
    e=[bound(C*sup*sum(comb(j,r)*n**(2*r)*fall(j-r,j-r)/(R-1)**(j-r+1) for r in range(j+1))) for j in range(4)]
    d=46
    if i==0:
        d=72
        # contour interpolation error on |x|=3/2
        s=Q(3,2);err=C*prod(s*s+a for a in v)/(R-s)
        e=[0]*4
    p=P([box(mid),box(half)],[0]*4,d)
    A=[]
    for col in zip(*data):
        c=[sum((a*b for a,b in zip(col,w)),Z) for w in zip(*basis)]
        if i==0:
            c=[a+fuzz(bound(err/s**j)) for j,a in enumerate(c)]
            # fold Cauchy tail starting at n=80 with weight j falling 3;
            # successive weighted terms have ratio <=3/4
            c.append(fuzz(bound(4*err/s**n)))
        A.append(P(c,e,d))
    return mode,p,[A[j:j+4] for j in range(0,16,4)]
