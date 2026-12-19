"""Exact stress tests for the constructions and counting constants.
These do not require any input files or floating-point cutoffs."""
from math import comb, isqrt
from fractions import Fraction as F

def pencils():
    # Test every integer order through 10^6. Also sample every jump
    # of m and h up to 1024 bits. Compare probabilities after clearing
    # denominators. Bound 2t/2^q by 1/12 once q>=81.
    def check(q):
        m=q.bit_length()
        t=4*m+1
        assert (1<<(m-1))<=q<1<<m and 2*(t+m+2)<=q
        assert q*q*(q*q-1)<1<<t
        if q<81:return
        t=3*m+1
        h=(q-t-1).bit_length()
        assert t<q and h<=m and 2*(t+2*h+6)<=q+1
        assert q>=24*t or 24*t<(1<<q)
        # For large q, 2^q>q. Check triple and pair bounds separately.
        assert 3*16*comb(q*q,3)<2*(1<<(2*t))
        assert 4*q*comb(q,2)<1<<t
        assert 2*(t+2*h)<=q
        assert 2*(5*m+1)<=q
    for q in range(76,10**6+1): check(q)
    for m in range(7,1025):
        for offset in (-1,0,1):
            for q in ((1<<m)+offset,(1<<(m-1))+3*m+1+offset):
                if q>=76:check(q)
    print('pencils OK for 76..1000000 and jumps through 1024 bits')

def flags():
    # r=floor(log2 q), r>=40. t<=3r and u<=r/4. Outer bounds decrease
    # for r>=40 or u>=7 as verified by the worst ratio at the left endpoint.
    r=40
    t=3*r
    geom=2*(F(t**2,2)+F(t**3,6)+F(t**6,48))/(1<<r)
    empty=F(2*t,1<<r)
    extra=F(3*r*r,4*(1<<(r//2)))
    u=7
    events=F(9*(u*u+1),4*4**u)
    assert geom< F(1,8) and empty<F(1,100) and extra<1 and events<F(1,100)
    assert (r+1)**6 < 2*r**6 and (r+1)**4 < 2*r**4 and (u+1)**2+1 < 4*(u*u+1)
    print('q>=2^40 envelope at left endpoint, geometry, empty, extra, other bad events')
    print(geom,empty,extra,events)
    for r in range(40,2049):
        for q in [(1<<r),(1<<(r+1))-1,isqrt(2<<(2*r))]:
            n=q*q+q+1
            u=isqrt(((n-1).bit_length()-1)//2)+1
            t=(n-1).bit_length()+2*u+9
            assert 4*u<=r and t<=3*r
            assert (1<<(2*(u-1)**2))<n<=1<<(2*u*u)
            assert u*t*(q+1)*(1<<(2*u))<n
            assert (n**(u+1))*(1<<(7*u+2*u))<=1<<(t*u)
    print('exact tuple bound OK at 6027 sampled large orders')

def counting():
    # Over all k-bit words except a possibly forced omission.
    for a in range(1,513):
        moment=3*a*a-2*a
        for fixed in [0,1]:
            w=1
            total=0
            d=a-fixed
            for j in range(d+1):
                z=a-2*(j+fixed)
                assert a**4<=z**4+8*(j+fixed)*a**3
                total+=w*z**4
                w=w*(d-j)//(j+1)
            assert total==moment*(1<<d)
        if 3<=a<8:assert 8*a<=3*(1<<a)
        if a>=8:assert 8*a*moment<=3*a**4
    assert F(8,33)<F(1,4)
    assert F(32,5000)+F(3,4)+F(8,33)<1
    assert F(1,2)-F(2,33)>F(1,3)
    assert 1-F(32,5000)-F(1,2)-F(2,33)>F(1,3)
    for a in (1,2):
        assert 2*a==1<<a
    for q in range(2,512):
        n=q*q+q+1
        for x in {0,1,q,q+1,min(32*q,n),n//3+1,n-1,n}:
            assert n*(q+x)-(q+1)**2*x==q*(n-x)
            if x>=32*q: assert 33*q*(n-x)<n*(q+x)
            if x>n//3: assert n-x<=2*(q+x)
    print('fourth moments a=1..512, tangent and constants OK')

if __name__=='__main__':
    assert __debug__
    pencils()
    flags()
    counting()
