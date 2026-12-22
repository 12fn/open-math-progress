"""Certified open height intervals. Standard library, no numeric root finder."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, comb


# Rational polynomials, ascending coefficient order.
def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def add(p,q,r=1):
    z = p+[0]*max(len(q)-len(p),0)
    for j,c in enumerate(q):
        z[j] += r*c
    return trim(z)


def product(p,q):
    z = [0]*(len(p)+len(q)-1)
    for j,c in enumerate(p):
        if c:
            for k,d in enumerate(q):
                if d:
                    z[j+k] += c*d
    return trim(z)


def divide(p,q):
    assert q
    p = p[:]
    u = [0]*(len(p)-len(q)+1)
    while len(p)>=len(q):
        k = len(p)-len(q)
        u[k] = F(p[-1],q[-1])
        p = add(p,[0]*k+q,-u[k])
    return u,p


def evaluate(p,x):
    y = 0
    for c in reversed(p):
        y = y*x+c
    return y


@lru_cache(None)
def primitive(n):
    # (z^n-1) split by order. Remove reciprocal pairs by extracting
    # z^(-deg/2) Phi_n(z) as a polynomial in z+1/z.
    p = [-1]+[0]*(n-1)+[1]
    for j in range(1,n):
        if n%j==0:
            p,r = divide(p,primitive(j)[0])
            assert not r
    p = [int(c) if F(c).denominator==1 else F(c) for c in p]
    if n<3:
        return p,None
    k = (len(p)-1)//2
    assert p==p[::-1] and len(p)==2*k+1
    u,v = [2],[0,1]
    m = [p[k]]
    for j in range(1,k+1):
        m = add(m,v,p[k+j])
        u,v = v,add([0]+v,u,-1)
    assert len(m)==k+1 and m[-1]==1
    return p,m


def real_field(n):
    m = primitive(n)[1]
    lo,hi = 2-F(40,n*n),F(2)
    assert evaluate(m,lo)<0<evaluate(m,hi)

    class Real:
        """An element of Q[2 cos(2 pi/n)], reduced modulo its minimal polynomial."""
        def __init__(self, v):
            if isinstance(v,Real):
                self.v = v.v
            elif isinstance(v,list):
                self.v = divide(v,m)[1] if len(v)>=len(m) else trim(v)
            else:
                self.v = [v] if v else []

        def __bool__(self):
            return bool(self.v)

        def __neg__(self):
            return Real([-q for q in self.v])

        def __add__(self,y):
            return Real(add(self.v,Real(y).v))

        __radd__ = __add__

        def __sub__(self,y):
            return Real(add(self.v,Real(y).v,-1))

        def __rsub__(self,y):
            return (-self)+y

        def __mul__(self,y):
            return Real(product(self.v,Real(y).v))

        __rmul__ = __mul__

        def inverse(self):
            p,q = m,self.v
            a,b = [],[1]
            while q:
                h,r = divide(p,q)
                p,q = q,r
                a,b = b,add(a,product(h,b),-1)
            assert len(p)==1
            return Real([F(c,p[0]) for c in a])

        def sign(self):
            nonlocal lo,hi
            if not self:
                return 0
            while True:
                L=R=0
                for c in reversed(self.v):
                    vals = L*lo,L*hi,R*lo,R*hi
                    L,R = min(vals)+c,max(vals)+c
                if L>0:
                    return 1
                if R<0:
                    return -1
                mid = (lo+hi)/2
                if evaluate(m,mid)>0:
                    hi=mid
                else:
                    lo=mid

    return Real


def parameters(n,v):
    Real = real_field(n)
    u,vv = Real(2),Real([0,1])
    y = vv
    for j in range(1,n//2+1):
        if j==v:
            a = (2-vv)*F(1,4)
        if j==n//2:
            b = (2-vv)*F(1,4)
        u,vv = vv,vv*y-u
    assert (b-a).sign()>=0 and a.sign()>0 and (1-a).sign()>0
    return a,b


def polynomial(a,b,e,g2):
    d = 1-a
    if not e: # ordinary test in H
        zero = a-a
        p = [(a-b)*d*d,zero,2*a*d,zero,a*b]
        while not p[0]:
            p.pop(0)
        return p
    U = d*(g2.inverse() if hasattr(g2,"inverse") else F(1,g2))
    p = [(b-a)*U*U,2*e*d*(2*a-b)*U,d*(b-4*a*d)-(b-a)*U*U,
         2*e*(b*d-a)*U,4*a*d-b+2*a*U,a-a,a*b]
    return [sum(p[j]*comb(j,k) for j in range(k,7)) for k in range(7)]


def sturm(p):
    # Field polynomials. Normalize each row by a positive factor.
    chain = [p]
    q = [j*p[j] for j in range(1,len(p))]
    while q:
        scale = q[-1].inverse()*q[-1].sign()
        q = [v*scale for v in q]
        r = chain[-1][:]
        while len(r)>=len(q):
            k = len(r)-len(q)
            c = r[-1]*q[-1].sign()
            for j,x in enumerate(q):
                r[j+k] -= c*x
            r = trim(r)
        chain.append(q)
        q = [-v for v in r]
    return chain


def variations(chain,y):
    signs = [(p[-1] if y is None else evaluate(p,y)).sign() for p in chain]
    s = [v for v in signs if v]
    return sum(i!=j for i,j in zip(s,s[1:]))


def isolate(p,tol):
    # Never evaluate the root count at a zero of p.
    chain = sturm(p)
    chains = [chain]
    while len(chains[-1][-1])>1:
        chains.append(sturm(chains[-1][-1]))
    lo,hi = F(0),F(1)
    assert p[0]
    a,b = variations(chain,lo),variations(chain,None)
    while not evaluate(p,hi) or variations(chain,hi)!=b:
        hi *= 2
    work = [(lo,hi,a,b)]
    roots = []
    while work:
        lo,hi,a,b = work.pop()
        if a==b:
            continue
        assert a>b
        if a-b==1 and hi-lo<tol and lo>0 and (not roots or roots[-1][1]<lo):
            mult = 1+sum(variations(c,lo)-variations(c,hi) for c in chains[1:])
            roots.append((lo,hi,mult))
            continue
        mid = (lo+hi)/2
        while not evaluate(p,mid):
            mid = (mid+hi)/2
        v = variations(chain,mid)
        work.extend([(mid,hi,v,b),(lo,mid,a,v)])
    return roots


def solve(n,v,g,other=None,digits=8,square=False):
    if n<3 or digits<0:
        raise ValueError('Use n >= 3 and digits >= 0')
    g = F(g)
    v %= n
    v = min(v,n-v)
    if (other is not None and g!=F(other)) or gcd(n,v)>1:
        return []
    e = (g>0)-(g<0)
    g2 = abs(g) if square else g*g
    a,b = parameters(n,v)
    p = polynomial(a,b,e,g2)
    shift = (1-e) if e else 0
    # Display interval endpoints in height units using outward rounding.
    scale = g2 if e else F(1)
    unit = 10**digits

    def fmt(i):
        if not digits:
            return str(i)
        return f'{i//unit}.{i%unit:0{digits}d}'

    def floor_height(x):
        v = (x+shift)**2*scale*unit**2
        return isqrt(v.numerator//v.denominator)

    lower = floor_height(F(0))
    start = fmt(lower) if lower**2==scale*shift**2*unit**2 else 'Hmin'
    ans = [f'Hmin = {shift} * sqrt({scale})'] if start=='Hmin' else []
    roots = isolate(p,F(1,unit)/(2+scale))
    stable = p[0].sign()>0
    left = start
    intervals = []
    prev = lower
    for idx,(lo,hi,mult) in enumerate(roots,1):
        r = f'H{idx}'
        l,u = floor_height(lo),floor_height(hi)+1
        if l<=prev:
            ans.append('Rounding overlaps a preceding bound. Increase --digits for separated displays.')
        prev = u
        ans.append(f'{fmt(l)} < {r} < {fmt(u)}  (multiplicity {mult})')
        if stable:
            intervals.append(f'({left}, {r})')
        left = r
        if mult%2:
            stable = not stable
    assert stable
    intervals.append(f'({left}, infinity)')
    return ans+['Prestress stable on '+' U '.join(intervals)]


if __name__=='__main__':
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('n',type=int)
    args.add_argument('v',type=int)
    args.add_argument('g',type=F,help='signed outward offset in radii, e.g. -0.21')
    args.add_argument('other',type=F,nargs='?',help='second offset, defaults to g')
    args.add_argument('--square',action='store_true',help='enter offsets as g*abs(g)')
    args.add_argument('--digits',type=int,default=8)
    result = solve(**vars(args.parse_args()))
    print('\n'.join(result or ['No prestress stable heights.']))

