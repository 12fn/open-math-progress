"""Solve the two first-step boundary problems by forward shooting with integers."""
from math import lcm
from fractions import Fraction

def solve(N, a, b, c, d):
    # Harmonic h has h0=0,h1=1. Solve (P-I)v=-h with v0=v1=0.
    # At step i the common multiplier is prod_{j<i} f_j, and also
    # H for v. dh, dv are the preceding differences in these units.
    # Carry derivatives in a (in units of b) through the same equations.
    H = lcm(*range(1,N))
    scale = h = dh = 1
    v = dv = hp = dhp = vp = dvp = 0
    for i in range(1,N):
        k = N-i
        f, g = a*(i-1)+b*k, c*i+d*(k-1)
        assert min(f,g)>0
        if i==1: first=f-g
        fp = b*(i-1)
        # H f / lambda_i
        cost = N*((H//k)*f + (H//i)*g)
        dvp = g*dvp - cost*hp - N*(H//k)*fp*h
        dv = g*dv - cost*h
        vp = f*vp + fp*v + dvp
        v = f*v + dv
        dhp *= g
        dh *= g
        hp = f*hp + fp*h + dhp
        h = f*h + dh
        scale *= f
    # h/h_N is the hitting probability. v-(v_N/h_N)h vanishes at
    # both boundaries. Dividing its first value by h_1 gives T.
    assert first>0 and f-g<0
    return scale,dh,h,-v,H*h, v*hp-vp*h,H*h*h

def check(N, game, digits):
    A,B,D,U,V,der,den=solve(N,*game)
    assert min(A,B)*N>D and 0<U<V*N*(N-1)
    for x,y,s in zip((N*A,N*B,U),(D,D,V*N*(N-1)),digits.split()):
        assert x*10**len(s.split('.')[1])//y==int(s.replace('.',''))
    if N==2494 and game[0]==0:
        assert -1872*den*N*(N-1)<der<-1871*den*N*(N-1)
    print(N, 'verified', digits)

if __name__=='__main__':
    for a, digits in enumerate(['4.881693208 1.000010690 0.99999500033455',
                               '4.881693333 1.000008871 0.99999481319906']):
        check(2494,(a,10**10,5959814,9983794352),digits)
    check(2500,(0,10**7,5946,9983826),'4.883488374 1.000540319 0.999943865')
    check(3000,(0,10**7,5011,9985680),'5.134355472 1.002393461 0.991775437')
    check(3000,(1,10**8,50110,99856800),'5.134369738 1.002168302 0.991752478')
    check(10000,(0,10**5,16,99942),'6.648896995 1.150900467 0.949432715')
    check(10000,(1,10**6,160,999420),'6.652252426 1.054708732 0.940767666')
    A,B,D,U,V,*_=solve(150,-99999000000000,14800001000000000,3451111486,14688740199999524)
    assert 150*A*10000>23982*D and 150*B*100000>100009*D
    assert 99839634*150*149*V<10**8*U<99839635*150*149*V
    A,B,D,U,V,*_=solve(5,0,2,7,0)
    assert 15811*A==96*D and 15811*B==14406*D and 15811*U==303750*V
    assert Fraction(*solve(11,5,8,6,2)[3:5])==Fraction(24370755082901227,227543930400504)
    print('Signed game, derivative and both converse examples verified')
