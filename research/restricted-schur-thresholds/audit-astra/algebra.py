"""Exact symbolic checks for proof.md. No third-party packages.
Encode x,y,z by T,T^5,T^25. Each input expression has total degree <=4,
so every monomial maps injectively to a power of T. Polynomial coefficients
are exact rationals. Compare all coefficients, including the omitted zeros.
"""
from fractions import Fraction
from pathlib import Path
import json

base = Path(__file__).resolve().parent.parent

class Poly(tuple):
    def __new__(cls, seq):
        a = list(seq)
        while a and a[-1] == 0:
            a.pop()
        return super().__new__(cls,a)
    def __add__(self,v):
        v = coerce(v)
        a = list(self)+[0]*max(0,len(v)-len(self))
        for i,t in enumerate(v):
            a[i] += t
        return Poly(a)
    __radd__ = __add__
    def __neg__(self):
        return Poly(-a for a in self)
    def __sub__(self,v):
        return self+(-v)
    def __rsub__(self,v):
        return v+(-self)
    def __mul__(self,v):
        v = coerce(v)
        a = [0]*(len(self)+len(v))
        for i,b in enumerate(self):
            if b:
                for j,c in enumerate(v):
                    if c:
                        a[i+j] += b*c
        return Poly(a)
    __rmul__ = __mul__
    def __truediv__(self,n):
        return Poly(Fraction(a,n) for a in self)

def coerce(n):
    return n if isinstance(n,Poly) else Poly([n])

x,y,z = [Poly([0]*i+[1]) for i in (1,5,25)]

def C(t):
    return coerce(t)*(t-1)/2

def N(l,k):
    return k*k+((l+1)*(l-2)/2+2)*k+l*(l-2)

def quantities(l,k,s):
    a = k+C(l)
    j = l-s
    X = (s+1)*k+C(l)
    Y = j*X+C(j)+C(s+1)+k-l
    return a,X,Y,N(l,k)

def zero(expr):
    assert not coerce(expr),expr

def identities():
    l,s,m = x,y,z
    k = l+m
    c = C(l)
    a,X,Y,n = quantities(l,k,s)
    zero(n-(k*a+c+a-l))
    zero((k-1)+C(l-1)-(a-l))
    zero(Y-n-(-(k-1)*s*s+((l-1)*k-c-l+1)*s-m*a-c))
    zero(Y-n-(s*C(l-1)-(l-1)*s*s-c-m*(l+c-s*(l-1-s)+m)))
    zero(n-N(l-1,k)-((l-1)*k+2*l-3))
    ad,xd,yd,nd = quantities(l,l,1)
    zero(nd-yd-(2*l-2))
    zero(yd-l*(xd-1)+c-(l-1)*(l-4)/2)
    zero(n-2*(a-l)-((m+1)*2*l+(l-1)*a+C(l-1))
         -((m+1)*(a-2*l)-C(l-1)-m))
    zero((a+k*(l-1)-1)-((l-1)*l+C(l-1)+m*l)-(2*l-2))
    _,X,Y,n = quantities(coerce(3),z,1)
    zero(n-2*(X-1)-Y-(z-6)*(z+1))
    print("Ten polynomial identities passed.")

def signs(origin):
    s0,j0,m0 = origin
    s,m = s0+x,m0+z
    j = coerce(1) if j0 == 1 else j0+y
    l,k = s+j,s+j+m
    _,X,_,n = quantities(l,k,s)
    H = X-1
    B = (s+m)*l+C(s)
    if j0==1:
        return [2*(n-(2*H+B+2*l+1))]
    L = n-2*H+1
    v = L-B+C(j)
    h = j-1
    # Substitute the extremal T=V/j into the required inequalities and
    # multiply by j where needed. M=T-1-(l+s), h=j-1.
    twice_jM = 2*(v-j*(1+l+s))
    return [twice_jM-j*(4*(h+l-2)+5+h),
            2*(L-k*(l+s+h+1)-C(l)),
            2*(k*(v-j*j)-j*C(l)-j*(B+v-C(j)))]

def as_terms(p):
    for i,c in enumerate(p):
        if not c: continue
        t = (i%5,(i//5)%5,i//25)
        assert sum(t)<=4 and int(c)==c
        yield (*t,int(c))

def triple(s):
    return tuple(map(int,s.strip().split(',')))

def main():
    if not __debug__: raise RuntimeError('Use normal Python, assertions required')
    identities()
    data = json.loads((base/'cert/polynomials.json').read_text())
    table = {}
    for line in (base/'proof.md').read_text().splitlines():
        if line.startswith('|') and line.count(',')>=4:
            a,*rows = [triple(q) for q in line.split('|') if q.strip()]
            assert a not in table
            table[a] = rows
    origins = {(s,7-s,1) for s in range(1,7)} | {(1,3,4),(2,2,4),(2,1,4)}
    assert set(table)==origins
    exceptions = {(1,2,1):[(-26,-9,-13),(-22,-15,0),(-20,-4,-2)],
                  (2,1,1):[(-20,-5,0)]}
    assert set(map(triple,data))==origins|set(exceptions)
    count = terms = nonneg = 0
    for key,encoded in data.items():
        anchor = triple(key)
        values = signs(anchor)
        triples = []
        negatives = []
        for p,raw in zip(values,encoded,strict=True):
            co = list(as_terms(p))
            assert sorted(co)==sorted(map(tuple,raw))
            r = tuple((p[i] if i<len(p) else 0) for i in [0,1,5])
            triples.append(tuple(map(int,r)))
            negatives.append(tuple(int(min(a,0)) for a in r))
            if anchor in origins:
                assert min(p)>=0
                nonneg += 1
            else:
                assert all(c>=0 or i in (0,1,5) for i,c in enumerate(p))
            count += 1
            terms += len(co)
        if anchor in origins:
            assert table[anchor]==triples
            print(key,'constant,x,y',triples)
        else:
            assert exceptions[anchor]==negatives
            print(key,'negative parts',negatives)
    print('Matched',count,'polynomials and',terms,'nonzero terms,',nonneg,
          'required nonnegative polynomials.')

if __name__=='__main__':
    main()
