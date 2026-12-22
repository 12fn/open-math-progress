"""Recursive construction for all odd lengths. Run with two arguments to emit supports."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
from expand import cyclic, lift, read

def remainder(x,d):
    while x.bit_length()>=d.bit_length():
        x ^= d << (x.bit_length()-d.bit_length())
    return x

@lru_cache(None)
def modulus(q):
    """Find a monic irreducible of degree log2(q) by trial division."""
    for f in range(q+1,2*q,2):
        if all(remainder(f,d) for d in range(3,1<<((q.bit_length()-1)//2+1),2)):
            return f
    raise ArithmeticError(q)

def binary_blocks(q,lengths):
    f=modulus(q)
    def times(x,y):
        z=0
        while x:
            if x&1: z ^= y
            x >>= 1
            y <<= 1
            if y&q: y ^= f
        return z
    for x,y in product(range(q),repeat=2):
        b=[(0,y)]
        for i,n in enumerate(lengths[1:],1):
            z=x^times(i-1,y)
            if z<n: b.append((i,z))
        yield b

def affine_blocks(r):
    # GF(9), integer a+3b represents a+b*i where i^2=-1.
    def mul(x,y):
        a,b=x%3,x//3
        c,d=y%3,y//3
        return (a*c-b*d)%3+3*((a*d+b*c)%3)
    def add(x,y):
        return (x%3+y%3)%3+3*((x//3+y//3)%3)
    dirs=[(1,z) for z in range(9)]+[(0,1)]
    pts=[(i,j,mul(j+1,x),mul(j+1,y)) for i,(x,y) in enumerate(dirs)
         for j in range(8 if i<9 else r)]
    for a,b in product(range(9),repeat=2):
        if a or b:
            yield [(i,j) for i,j,x,y in pts if add(mul(a,x),mul(b,y))==1]

@lru_cache(None)
def frame(n,a):
    return read(f'frames/{n}-{a}')

def family(v,s):
    if not(v%2==s%2==1 and 0<v<=s<2*v): raise ValueError((v,s))
    if (v,s)==(5,7):
        yield from read('five-seven.txt')
        return
    if v<=79:
        yield from cyclic(v,s)
        return
    n=(v-1)//2
    if 73<=n<80:
        lengths=[8]*9+[n-72]
        blocks=affine_blocks(n-72)
    else:
        q=1<<((n//5).bit_length()-1)
        lengths=[q]*(n//q)+([n%q] if n%q else [])
        blocks=binary_blocks(q,lengths)
    h=(s-v)//2
    last=min(h,lengths[-1])
    if lengths[-1]==2 and last==1: last=0
    h-=last
    V,S={},{}
    p=m=1
    for i,count in enumerate(lengths):
        num=last if i==len(lengths)-1 else min(h,count)
        h-=num if i<len(lengths)-1 else 0
        X,Y=[0],[0]
        for j in range(count):
            V[i,j]=[p,p+1]
            p+=2
            width=4 if j<num else 2
            S[i,j]=list(range(m,m+width))
            m+=width
            X+=V[i,j]
            Y+=S[i,j]
        local=list(family(len(X),len(Y)))
        used={x for a,b,c,d in local if 0 in (c,d) for x in (a,b)}
        z=next(i for i in range(len(X)) if i not in used)
        X[z],X[0]=X[0],X[z]
        yield from lift(local,X,Y)
    for b in blocks:
        b.sort(key=lambda x:-len(S[x]))
        a=sum(len(S[x])==4 for x in b)
        yield from lift(frame(len(b),a),sum((V[u] for u in b),[]),sum((S[u] for u in b),[]))

if __name__=='__main__':
    for row in family(int(sys.argv[1]),int(sys.argv[2])):print(*row)
