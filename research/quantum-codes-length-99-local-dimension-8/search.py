"""Regenerate the orbit certificate by binary elimination and seeded sampling."""
import random
import sys

def mul(x,y):
    ans=0
    while y:
        if y&1: ans ^= x
        y >>= 1
        x <<= 1
        if x&128: x ^= 131
    return ans

def sq(x):
    return mul(x,x)

def orbit(x):
    s=[x]
    while sq(s[-1])!=x:
        s.append(sq(s[-1]))
    return s

def power(x,e):
    p=1
    for _ in range(e):
        p=mul(p,x)
    return p

def tr(x):
    y=x
    for _ in range(6):
        x=sq(x)
        y ^= x
    return y

def radical(a,b):
    return a ^ power(a,64) ^ b ^ power(b,32)

def good(a,b):
    if radical(a,b): return False
    for x in range(2,128,2):
        if mul(a,sq(x)) ^ power(mul(a,x),64) ^ mul(b,sq(sq(x))) ^ power(mul(b,x),32) == 0:
            return False
    return True

def constraints(x,a,b):
    bits=0
    for i,c in [(2,a),(4,b)]:
        for e in sorted({j+i*k for j in range(7) for k in range(7)}):
            bits=2*bits+tr(mul(c,power(x,e)))
    return bits

def kernel(cols):
    basis={}
    for j,col in enumerate(cols):
        w=1<<j
        while col:
            p=col.bit_length()
            if p not in basis:
                basis[p]=col,w
                break
            v,m=basis[p]
            col ^= v
            w ^= m
        else:
            yield w

def solve():
    reps=[0]+[x for x in range(2,128) if min(orbit(x))==x][:14]
    options={a+(b<<7) for a in range(128) for b in range(128) if good(a,b)}
    # Use the first two twists. Solve the radical and commutation constraints.
    cols=[]
    for j,x in enumerate(reps):
        for k in range(14):
            a,b=(1<<k)&127,(1<<k)>>7
            extra=radical(a,b) if x else ((a&126)<<7) | (b&126)
            cols.append((constraints(x,a,b)<<112) | (extra<<(7*j+7 if x else 0)))
    ker=list(kernel(cols))
    rng=random.Random(99)
    for _ in range(3000000):
        z=0
        for v in ker:
            if rng.getrandbits(1): z ^= v
        if all((z>>(14*j))&16383 in options for j in range(len(reps))):
            for j,x in enumerate(reps):
                print(x,(z>>(14*j))&127,(z>>(14*j+7))&127)
            return
    raise RuntimeError("no candidate")

def witnesses():
    # Find a logical error by solving on the first r+1 sites.
    data=[tuple(map(int,s.split())) for s in open("orbits.txt")]
    D=[]
    for x,a,b in data:
        for _ in orbit(x):
            D.append((x,a,b))
            x,a,b=sq(x),sq(a),sq(b)
    for r,t in [(3,1),(4,0),(5,2),(6,1),(7,0)]:
        columns=[]
        for x,a,b in D[:r+1]:
            for k in range(1,7):
                w=1<<k
                y=mul(a,sq(w)) ^ power(mul(a,w),64) ^ mul(b,sq(sq(w))) ^ power(mul(b,w),32)
                s=0
                for j in range(r):
                    s=(s<<7) | mul(y,power(x,j))
                for h in range(t):
                    s=(s<<1) | tr(mul(mul(y,power(x,r)),1<<h))
                columns.append(s)
        word=next(kernel(columns))
        print(r,*[((word>>(6*i))&63)<<1 for i in range(r+1)])

if __name__=="__main__":
    if sys.argv[1:] == ["--words"]:
        witnesses()
    else:
        solve()
