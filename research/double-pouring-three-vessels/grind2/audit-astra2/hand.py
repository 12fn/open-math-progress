"""Individual checks of the hand constructions and their integer cutoffs."""
from fractions import Fraction as F
from itertools import permutations
from math import gcd
from random import Random
from samples import run

def phases(p,beta,extra,k):
    t=p.bit_length()-1
    ratio=F(5*(1<<(t+extra)),p)
    for c in (beta,1-beta):
        T=1<<k
        for m in range(int(T*c),min(T,int(T*c)+2)):
            val=(T*c-m)*ratio
            # At nu=5 both endpoints are strict, with 0 in their closure.
            if -F(m,T)<val<1+F(1-m,T):
                yield k,c,m

def beta(p):
    t=p.bit_length()-1
    if p==3:return F(2,5)
    if 3*p<=5*(1<<t):return F(1,3)
    return F(2,5)-F(1,15<<((t+3)//4*4))

def phase_checks():
    for t in range(2,129):
        p=(2<<t)-1
        R=(t+3)//4*4
        g=beta(p)
        triples=[u for k in range(R+6) for u in phases(p,g,0,k)]
        assert len(triples)<=3+R//2
        assert all(k in [0,1] or (k%4==3 and k<R) for k,c,m in triples)
        assert all(not list(phases(p,g,1,k)) for k in range(R+6))
    print('upper mantissa tests through t=128 passed')
    for p in [3,5,7]:
        triples=[u for k in range(12) for u in phases(p,beta(p),0,k)]
        assert all(not list(phases(p,beta(p),1,k)) for k in range(12))
        print('p',p,'phase k values',sorted(k for k,c,m in triples))
        if p==3:assert sorted(k for k,c,m in triples)==[0,1,3]
        else:
            rows={(u,w) for u,w in coeffs(p)}
            assert rows==({(-3,0),(3,3),(-1,0),(1,1)} if p==5 else {(-1,0),(1,1)})
            print('p',p,'signed rows',sorted(rows))

def coeffs(p):
    # Use all six elementary moves, with no prefix-width trimming.
    t=p.bit_length()-1
    rows=set(permutations((1,0,-1)))
    for _ in range(t-1):
        new=set()
        for r in rows:
            for i,j in permutations(range(3),2):
                s=list(r)
                s[i]=2*r[i]-r[j]
                new.add(tuple(s))
        rows=new
    return {(X-Z,-Z) for X,Y,Z in rows if 2*Y-X-Z==p}

def composite(p,M,n):
    t=p.bit_length()-1
    g=beta(p)
    b=int(n*g)
    if p==3:
        v=n//3-(1<<(M-1))
        return b-(b-(2 if v%3==1 else 1))%3
    rows=coeffs(p)
    possible=set(range(1,p))
    for k in range(M-t+1):
        j=M-t-k
        T=1<<k
        x=p<<j
        for _,c,m in phases(p,g,0,k):
            for u,w in rows:
                y=w*(n//p)-(u<<j)
                top=T*c*n-m*(n-x)
                if 0<y<x and top-T*x<=y<=top:
                    r=y*pow(T,-1,p)%p
                    possible.discard(r if g==c else -r%p)
    assert possible
    return b-(b-min(possible))%p

def concrete():
    rng=Random(1703)
    co=[];prop=[];e3=[]
    for M in range(12,49):
        U=1<<M
        for p in [3,5,7,11,13,19,29,31]:
            n=p*rng.randrange(5*U//p+1,28*U//(5*p)+1)
            co.append((M,n,p,composite(p,M,n)))
        for i in range(8):
            while True:
                n=rng.randrange(21*U//4+1,28*U//5+1)
                if (n-2*U)%3==0 and n%5 and (n-U)%5:break
            b=n//3
            b-=(b-2*n)%5
            prop.append((M,n,5,b))
            while True:
                q=rng.randrange(5*U//8+1,28*U//40+1,2)
                n=8*q
                if q%5 and n not in [5*U+8,11*U//2+8,21*U//4+8]:break
            b=(12*q+[0,3,-9,-1,-3][q%5])//5
            e3.append((M,n,2,b))
    for name,group in [('composite',co),('Proposition 3',prop),('e=3 main',e3)]:
        hits=run(group)
        assert all(hits),group[hits.index(0)]
        print('M 12..48',name,len(group),'safe')

def offsets():
    # Enumerate the intervals in (17) by subtracting the RHS constant.
    # Keep D_* rational until the final singleton check.
    tests=[(1,1),(1,2),(-1,1)]
    got=set()
    for sign,H in tests:
        for h in [3,-9,-1,-3]:
            c=24+2*h
            for a,b in [(0,0),(10,25),(30,35),(40,40),(60,60)]:
                lo,hi=sorted([sign*(a-c),sign*(b-c)])
                lo=max(lo,20*H)
                if hi<lo or lo>=F(112*H,5):continue
                assert hi==lo
                got.add((sign,H,h,lo))
    assert got=={(-1,1,3,20),(-1,1,-1,22),(1,1,-3,22),(1,2,-3,42)}
    print('equation (17)',sorted(got))
    for M in range(32,36):
        U=1<<M
        for offset in (8,16):
            if (M+offset//8)%2:continue
            assert (5*U+offset)%3==0
        for n in ([11*U//2+8,21*U//4+16] if M%4==1 else
                  [11*U//2+8] if M%4==3 else
                  [11*U//2+16,21*U//4+8] if M%4==0 else [11*U//2+16]):
            v=n*pow(U,-1,15)%15
            assert v%3==2 and v%5 in {2,4}
    print('hand replacements mod 15 checked')
if __name__=='__main__':
    phase_checks()
    offsets()
    concrete()
