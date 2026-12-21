"""Univariate polynomials, low powers first."""
from fractions import Fraction as Q
from math import gcd,lcm

def poly(*v):
    return P(v)

class P(tuple):
    def __new__(cls,L):
        v=[Q(L)] if isinstance(L,(int,Q)) else list(map(Q,L))
        while v and v[-1]==0:
            v.pop()
        return tuple.__new__(cls,v)
    def __add__(self,B):
        B=P(B)
        L=[Q(0)]*max(len(self),len(B))
        for a in self,B:
            for i,x in enumerate(a):
                L[i]+=x
        return P(L)
    __radd__=__add__
    def __neg__(self):return P(-x for x in self)
    def __sub__(self,B):return self+-P(B)
    def __rsub__(self,B):return -self+B
    def __mul__(self,B):
        B=P(B)
        L=[Q(0)]*(len(self)+len(B)-1)
        for i,x in enumerate(self):
            for j,y in enumerate(B):
                L[i+j]+=x*y
        return P(L)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        r=P(1)
        for _ in range(n):r*=self
        return r
    def divmod(self,B):
        B=P(B)
        assert B
        A=self
        R=P(0)
        while len(A)>=len(B):
            term=P([0]*(len(A)-len(B))+[A[-1]/B[-1]])
            R+=term
            A-=term*B
        return R,A
    def __mod__(self,B):return self.divmod(B)[1]
    def __floordiv__(self,B):
        q,r=self.divmod(B)
        assert not r
        return q
    def der(self):
        return P(i*x for i,x in enumerate(self) if i)
    def at(self,t):
        v=Q(0)
        for x in reversed(self):
            v=v*t+x
        return v
    def primitive(self):
        L=[int(x*lcm(*(a.denominator for a in self))) for x in self]
        return [x//gcd(*L) for x in L] if L else []
    def __repr__(self):
        return str(list(map(str,self)))
X=poly(0,1)

def common(A,B):
    while B:A,B=B,A%B
    return A
