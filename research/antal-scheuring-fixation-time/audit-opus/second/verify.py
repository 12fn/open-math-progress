"""Exact checks via derivatives of tridiagonal determinants. Standard library only."""
from fractions import Fraction as Fr
from math import lcm

def solve(n, pay):
    """Return integer numerators and a common denominator for both N*rho, T/T0."""
    a,b,c,d=pay
    # Leading minors at spectral parameter zero. Derivatives are stored
    # multiplied by the lcm of all i(n-i) used so far.
    prev2, prev = 0, 1
    slope2, slope = 0, 0
    scale = prodF = prodG = 1
    oldf = 0
    for i in range(1,n):
        k=n-i
        f=a*(i-1)+b*k
        g=c*i+d*(k-1)
        assert min(f,g)>0
        if i==1: left=f-g
        if k==1: right=f-g
        prodF*=f
        prodG*=g
        newscale=lcm(scale,i*k)
        nxt=(f+g)*prev-g*oldf*prev2
        deriv=((f+g)*slope-g*oldf*slope2)*(newscale//scale)
        deriv+=prev*(newscale//(i*k))*n*(i*f+k*g)
        slope2,slope=slope*(newscale//scale),deriv
        prev2,prev=prev,nxt
        oldf,scale=f,newscale
    size=scale*n*(n-1)
    return n*prodF*size,n*prodG*size,slope,prev*size,left,right

def trunc(num,den,digits=14):
    z=num*10**digits//den
    return f'{z//10**digits}.{z%10**digits:0{digits}d}'

def check(n,pay,mode='failure',expect=None):
    A,B,T,D,left,right=solve(n,pay)
    print(n, pay, f'  f1-g1={left}  f_last-g_last={right}')
    assert left>0 and right<0 and T<D and A>0 and B>0
    if mode=='failure':
        assert min(A,B)>D
    if mode=='converse':
        print('  A, B, T exact:',Fr(A,n*D),Fr(B,n*D),Fr(T*n*(n-1),D))
        assert B>D>A and Fr(T*n*(n-1),D)==Fr(303750,15811)
    vals=[trunc(x,D) for x in (A,B,T)]
    print('  N*A, N*B, T/T0 truncated:',*vals)
    if expect:
        for x,s in zip(vals,expect.split()):
            assert x.startswith(s), (s,x)
    print('  abs(strict margins) >=',*(trunc(abs(x-D),D) for x in (A,B,T)))
    return (T,D)

rows=[
(2500,(0,10000000,5946,9983826),'4.883 1.0005 0.99994'),
(3000,(0,10000000,5011,9985680),'5.134 1.0023 0.99177'),
(3000,(1,100000000,50110,99856800),'5.134 1.0021 0.99175'),
(10000,(0,100000,16,99942),'6.648 1.150 0.94943'),
(10000,(1,1000000,160,999420),'6.652 1.054 0.94076')]
if __name__=='__main__':
    for n in range(2,24):
        A,B,T,D,_,_=solve(n,(1,1,1,1))
        assert A==B==T==D
    print('neutral 2..23 OK')
    check(5,(0,2,7,0),'converse')
    for n,p,expect in rows:
        check(n,p,expect=expect)
    print('N=2494: perturb only a, both games feasible')
    t0,d0=check(2494,(0,10**10,5959814,9983794352))
    t1,d1=check(2494,(1,10**10,5959814,9983794352))
    assert t1*d0<t0*d1
    print('strict decrease at fixed b,c,d verified by cross multiplication')
    print('signed-payoff variant')
    check(150,(-99999000000000,14800001000000000,3451111486,14688740199999524))
