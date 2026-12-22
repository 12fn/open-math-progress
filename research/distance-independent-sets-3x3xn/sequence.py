"""Generate the reduced P,Q or print the counts for lengths 1 through n."""
import json
import sys
from pathlib import Path

class Poly(tuple):
    def __new__(cls, t):
        a=list(t)
        while a and not a[-1]: a.pop()
        return super().__new__(cls,a)
    def __add__(a,b):
        if isinstance(b,int): b=Poly([b])
        z=[0]*max(len(a),len(b))
        for i,c in enumerate(a): z[i]=c
        for i,c in enumerate(b): z[i]+=c
        return Poly(z)
    __radd__=__add__
    def __neg__(a): return Poly(-c for c in a)
    def __sub__(a,b): return a+-b
    def __rsub__(a,b): return b+-a
    def __mul__(a,b):
        if isinstance(b,int): return Poly(c*b for c in a)
        z=[0]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b): z[i+j]+=c*d
        return Poly(z)
    __rmul__=__mul__
    def __pow__(a,n):
        return Poly([1]) if n==0 else a*(a**(n-1))
x=Poly([0,1])
def dot(a,b):return sum(c*d for c,d in zip(a,b))
def mul(A,v):return [dot(row,v) for row in A]
def pair(u,v):return dot([4*u[0],4*u[1],u[2]],v)
a,b,c,d=1+x*x,x,2*x,x*x
A=[[a*a,2*a*b,b*b],[a*c,a*d+b*c,b*d],[c*c,2*c*d,d*d]]
tr=A[0][0]+A[1][1]+A[2][2]
delta=a*d-b*c
def gen(m):
    t=Poly([0]*m+[1]*m)
    u=[Poly([1]*(m+i)) for i in range(3)]
    v=mul(A,u)
    P=x*(pair(u,u)*(1-t*tr+t*t*delta*tr)+t*pair(u,v)*(1-t*tr)+t*t*pair(v,v))
    Q=1-t*tr+t*t*delta*tr-(t*delta)**3
    return P,Q

def coefficients(ell):
    if ell < 1:
        raise ValueError("distance must be positive")
    if ell <= 6:
        entry=json.loads((Path(__file__).parent/'cert'/'small.json').read_text())[ell-1]
        return entry['P'],entry['Q']
    return gen(ell-3)

def terms(ell,n):
    P,Q=coefficients(ell)
    a=[0]
    for j in range(1,n+1):
        a.append((P[j] if j<len(P) else 0) -
                 sum(Q[k]*a[j-k] for k in range(1,min(len(Q),j+1))))
    return a[1:]

if __name__=='__main__':
    ell=int(sys.argv[1])
    if len(sys.argv)==2:
        P,Q=coefficients(ell)
        print(json.dumps(dict(P=P,Q=Q)))
    else:
        for n,value in enumerate(terms(ell,int(sys.argv[2])),1):
            print(n,value)
