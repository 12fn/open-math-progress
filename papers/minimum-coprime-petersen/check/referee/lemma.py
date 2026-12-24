# Numerical claims of the matching lemma in exact rationals, written from the prose
from fractions import Fraction as F
from math import factorial
def primes(N):
    s=bytearray([1])*(N+1); s[0:2]=b'\0\0'
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=bytes(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]
P=[p for p in primes(10000) if p>=11]
S2=sum(F(1,p*p) for p in P)+F(1,10000); assert S2<F(31,1000)
S1=sum(F(1,p) for p in P if p<=512); assert S1<1
m=512; miss=3*(F(31,1000)+F(2,512)+F(1,2*m))+F(3,m); assert miss<F(114,1000)
a=F(138,1000); assert a*(1-a)>F(114,1000)
print('S2',float(S2),'S1',float(S1),'miss',float(miss),'a(1-a)',float(a*(1-a)))
def Pr(r):
    x=1
    for p in P[:r]: x*=p
    return x
def Dr(r,d):
    x=F(1)
    for p in P[:r]: x*=1-F(d,p)
    return x
kk={9:2,10:3,11:3,12:4,13:4}; mn=9
for j in range(9,24):
    r=0
    while Pr(r+1)<=430*2**(j+1): r+=1
    k=kk.get(j,r); assert k<=r
    val=Dr(k,3)-sum(F(3,p) for p in P[k:r])-F(4**k-1+3*(r-k),2**j)
    print(j,'r',r,'k',k,float(val)); mn=min(mn,val); assert val>a
assert Pr(19)>(430*2**24)**3
right=1-sum(F(1,p) for p in P[:18])-F(18,512); print('right',float(right)); assert right>a
for d,b,R in ((3,1,7),(1,3,18)):
    M=2**24
    assert 10*(1+d)**R<M*Dr(R,d)
    # monotone in r for r<=R
    assert all(10*F((1+d)**r)/Dr(r,d)<M for r in range(R+1))
    assert F(4300*(1+d)**(R+1))**b<Pr(R+1)*Dr(R+1,d)**b
    for p in P[R+1:]: assert p*(1-F(d,p))**b>(1+d)**b
    print('d',d,'10(1+d)^R/D_R/2^24',float(10*(1+d)**R/Dr(R,d)/M),'second ratio',float(F(4300*(1+d)**(R+1))**b/(Pr(R+1)*Dr(R+1,d)**b)))
# F domination, for every p>=11: p*((1-3/p)^-2 -1) decreasing in p; check at 11
assert 11*((1-F(3,11))**-2-1)<=10 and 11*((1-F(1,11))**-6-1)<=10
def expub(x): # Taylor to degree 12 + geometric tail
    s=sum(x**i/factorial(i) for i in range(13)); t=x**13/factorial(13); return s+t/(1-x/14)
e1=expub(F(31,100)); e2=expub(F(10,3)); print(float(e1),float(e2)); assert e1<F(137,100) and e2<30
assert 430<21**2
tot=F(137,100)+F(21,4096)*30; print('mean',float(tot)); assert tot<F(154,100) and F(154,100)/F(81,100)<2 and 2*a*a<a
assert 505+420*512<430*512
print('smallest m with 505+420m<430m:',51,'  m^2>430m needs m>430')
