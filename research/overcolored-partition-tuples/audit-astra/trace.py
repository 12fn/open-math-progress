#!/usr/bin/env python3
"""Finite diagnostic trace of proof.md, separate from the counts and exact
polynomial checks. Run with python3 -B trace.py after counts.py."""
from algebra import read_table, insist
from array import array
from pathlib import Path
from math import isqrt
from sys import byteorder

def pack(a):
    digits=array('I',a)
    insist(digits.itemsize==4,'requires 32-bit unsigned int')
    if byteorder=='big': digits.byteswap()
    return int.from_bytes(digits.tobytes(),'little')


class Q:
    """F5[q]/(q^N), with one 32-bit slot per coefficient in integer products."""
    def __init__(self,cs):
        self.c=[v%5 for v in cs]
        insist(len(self.c)==N,'length')
    def __add__(self,b):
        return Q(x+y for x,y in zip(self.c,b.c))
    def __sub__(self,b):
        return Q(x-y for x,y in zip(self.c,b.c))
    def __rmul__(self,v):
        return Q(v*x for x in self.c)
    def __mul__(self,b):
        insist(16*N<2**32,'carry')
        z=(pack(self.c)*pack(b.c)) & ((1<<(32*N))-1)
        cs=array('I')
        cs.frombytes(z.to_bytes(4*N,'little'))
        if byteorder=='big': cs.byteswap()
        return Q(cs)
    def __pow__(self,n):
        if n<0: return self.inv()**(-n)
        if n in (0,1): return self if n else one
        h=self**(n//2)
        return (self*(h*h)) if n%2 else (h*h)
    def inv(self):
        insist(self.c[0]==1,'unit')
        b=one
        for _ in range((N-1).bit_length()):
            b=b*(2*one-self*b)
        self.check_inverse(b)
        return b
    def check_inverse(self,b): eq('inverse',self*b,one)
    def D(self,n=1):
        return Q(v*i**n for i,v in enumerate(self.c))
    def E(self):
        return Q(0 if i%2 else self.c[i//2] for i in range(N))

def eq(name,x,y):
    if x.c!=y.c:
        i=next(i for i,(a,b) in enumerate(zip(x.c,y.c)) if a!=b)
        raise ValueError(name,i,x.c[i],y.c[i])

def mon(i):
    return Q(int(j==i) for j in range(N))

def theta(s):
    a=[0]*N
    h=isqrt(N-1)
    for i in range(-h,h+1):
        a[i*i]+=s if i%2 else 1
    return Q(a)

def finite():
    global N,one
    N=65
    one=mon(0)
    zero=mon(N)
    W=[one]
    for i in range(1,4*(N-1)+1): W.append(W[-1]*(one-mon(i)))
    I=[x.inv() for x in W[:N]]+[W[N-1].inv()]*(len(W)-N)
    oldT=[]
    oldH=one
    for n in range(2*(N-1)+1):
        t=[(-1)**k*mon(k*k)*W[n]**2*I[n-k]*I[n+k] if k*k<N else zero
           for k in range(n+1)]
        H=2*sum(t,zero)-one
        eq('finite product',H*W[n].E(),W[n]**2)
        if n:
            eq('H recurrence',(one-mon(2*n))*H,(one-mon(n))**2*oldH)
            g=[(mon(n-k)-mon(2*n))*t[k] for k in range(n+1)]+[zero]
            for k in range(n+1):
                down=(one-mon(n))**2*(oldT+[zero])[k]
                eq('vertical',down,(one-mon(n-k))*(one-mon(n+k))*t[k])
                eq('across',(one-mon(n+k+1))*(t+[zero])[k+1],
                   (mon(n-k)-one)*mon(2*k+1)*t[k])
                eq('telescoping',(one-mon(2*n))*t[k]-down,g[k]-g[k+1])
        oldT,oldH=t,H
    eq('theta limit',H,theta(-1))
    print('Appendix: N=0..128, all k incl. both edges, through degree 64 OK')

def trace():
    global N,one
    N=5001
    one=mon(0)
    A,C=theta(-1),theta(1)
    W=one.c[:]
    for j in range(1,N):
        for h in range(N-1,j-1,-1): W[h]=(W[h]-W[h-j])%5
    f=Q(W)
    eq('Euler product',A*f.E(),f**2)
    eq('dup1',A*C,A.E()**2)
    eq('dup2',A**2+C**2,2*C.E()**2)
    ia=A.inv()
    U=A.E()*ia
    iu=U.inv()
    x=U**4
    z=x**2
    P=one-z+z**2
    eq('4',2*U**2*x.E(),one+x)
    eq('5',A**8*P,one)
    L=U.D()*iu
    M=2*A**4*(z-one)
    for Y in (L,M): eq('6',4*(one+x)*Y.E(),(x-one)*Y)
    eq('L=M',L,M)
    eq('7a',A.D(),2*A**13*(z-one)*z*(one-2*z))
    eq('7u',U.D(),2*A**12*U*(z-one)*P)
    print('Signed product, duplication, (4)-(7) through degree 5000 OK')
    prefixes=(Path(__file__).parent/'prefix.txt').read_text().splitlines()
    for i,row,v,w in read_table():
        r,s,k,off,extra,c,m,b,j,l,t,d,alpha,beta=row
        a1,a2,a3,cs=prefixes[i-1].split()
        insist((r,s,k)==tuple(map(int,(a1,a2,a3))),'row')
        B=Q(map(int,cs))
        eq('2',B*(A*U)**(r*k),U**(s*k))
        F=A**m*U**b
        G=A**t*U**d*(alpha*one+beta*z)
        V=ia**j*iu**l
        eq('shift',B,F*V**25)
        for X,Y in [(F,G),(B,G*V**5)]:
            eq('projection',X-X.D(4),Y**5)
            eq('support',Y.D(3),c*Y.D())
            insist(X.c[::5]==Y.c[:(N+4)//5],i,'extraction')
        print(i,'(2), shift, both pairs in (3), two U_5 outputs through degree 1000 OK')

if __name__=='__main__':
    finite()
    trace()
