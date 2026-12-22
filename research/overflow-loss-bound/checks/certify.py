"""Exact checks for the sharp two-sided result in proof.md. Python 3 standard library."""
from fractions import Fraction as F
from math import isqrt

S = 10**18  # An interval (l,r) denotes [l/S,r/S].
S2 = S*S

def check(b, *msg):
    if not b:
        raise ArithmeticError(msg)

def ceil(n, d):
    check(d > 0)
    return -((-n)//d)

def root(n, d=1):
    x = isqrt(n*S2//d)
    return x, x+1

def atan_inv(m):
    # Alternating series, exact fractions. First omitted term is positive.
    a = sum(F((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(24))
    return a, a + F(1,49*m**49)

def c_bounds():
    a,b = atan_inv(5)
    d,e = atan_inv(239)
    l,r = 8*a-2*e, 8*b-2*d  # pi/2
    return root(l.numerator,l.denominator)[0], root(r.numerator,r.denominator)[1]

C = c_bounds()

def check_upper():
    check(5*S < 4*C[0] and 500*C[1] < 627*S)
    check(81*2*C[1]**2 < 256*S2)
    for h,b2,b3 in [(F(3,10),1973,2428),(F(1),1948,2319)]:
        x = F(627,500)+h
        for b,g in [(b2,2),(b3,3)]:
            x += 1/x
            check(x-3*h/4 < F(b,1000) and b*b < 2*g*1000**2)
    print('Upper comparison constants verified.')

# Exact discrete h values are indexed by n. The symbol n=0 means h=0 (limit).
def H(n):
    return root(1,n) if n else (0,0)

def Z(g,n):
    """sqrt(g) J(h/sqrt(g))."""
    l,r = H(n)
    if 0 < g*n < 1000:
        # Inverse Erlang B for m servers at load m, multiplied by h.
        m = g*n
        a,b = l,r
        for j in range(1,m+1):
            l,r = a+j*l//m, b+ceil(j*r,m)
        return l,r
    # c sqrt(g) + 2h/3, with upper remainder c h^2/(9 sqrt(g)).
    a,b = root(g)
    return (C[0]*a//S + 2*l//3,
            ceil(C[1]*b,S) + ceil(2*r,3) + ceil(C[1]*r*r,9*a*S))

def idle(n,u,g):
    """p_h(u), at a point u/S. Enclose the continued fraction from (4)."""
    lo,hi = H(n)
    # At g=2 the slower convergence requires more terms.
    K = 400 if g==2 else 160
    kmax = min(n,K) if n else K
    l,r = 0, (0 if kmax == n else S)
    check(u > 0)
    for k in range(kmax-1,-1,-1):
        # Numerator S^2 (1-k h^2), denominator S (u_real+(2k+2)h+(k+2) r_next).
        a = u + (2*k+2)*lo + (k+2)*l
        b = u + (2*k+2)*hi + (k+2)*r
        check(S2-k*hi*hi > 0)
        l,r = (S2-k*hi*hi)//b, ceil(S2-k*lo*lo,a)
    return l,r

def ratio_bounds(pl,pr,zl,zr):
    check(pl>0 and zl>0)
    return S**3//(pr*zr), ceil(S**3,pl*zl)

def band(low,high):
    """Enclose all h between H(low) and H(high), in *increasing h* order."""
    x,X = H(low)[0],H(high)[1]
    check(x <= X)
    u,v = S2//Z(1,high)[1],ceil(S2,Z(1,low)[0])
    result = {}
    for g in range(2,26):
        # p increases with neither argument. The next u = u+p increases in u.
        pl = idle(high,v,g)[0]
        pr = idle(low,u,g)[1]
        result[g] = ratio_bounds(pl,pr,Z(g,low)[0],Z(g,high)[1])
        if g < 25:
            u,v = u+idle(high,u,g)[0], v+idle(low,v,g)[1]
    # y_25 and the barrier for all subsequent g.
    check(u+2*x >= 6*S, 'y small',low,high)
    check(2*(v+2*X)**2 + 12*(S2-x*x) + S2 <= 100*S2+10*x*S,
          'barrier',low,high)
    return result

def check_small_h(lim):
    """Rational constant checks for section 9, including its strict slope."""
    c,d = (F(i,S) for i in C)
    a,b = (F(i,S) for i in lim)
    l,r = (F(i,S) for i in root(2))
    check(F('1.25331') < c < d < F('1.25332'))
    check(F('.79788') < 1/d < 1/c < F('.79789'))
    pl,pr = 1/(r*d*b),1/(l*c*a)
    check(pr < F('.568'))
    check(F('.73219') < 1/(1/c+pr) < 1/(1/d+pl) < F('.73220'))
    check(F('.424') < 2/(3*d*(d+F('.001'))))
    check((F(2,3)+F('.001')*d/9)/c**2 < F('.425'))
    u,v = F('.79788'), F('.79789')
    m,M = F('.73219'), F('.73220')
    check(F('.4157') < 1-v*M < 1-u*m < F('.4159'))
    check(F('.4003') < m-v*F('.4159') < M-u*F('.4157') < F('.4006'))
    check(2*F('.4157')-v*F('.4006') > F('.5117'))
    check(3*F('.4006')-u*F('.5117') < F('.794'))
    check(F('.424')*F('.4157')+F('.5117')/3-F('.794')/4000 > F('.346'))
    check(F('.346')/(M*(M+F('.000346')))-F('.425') > F('.219'))
    check(F(2,3)+d/(9000*l) < F('.667'))
    check(F('.667')*F('.568') < F('.219')*l*c)
    print('Small h inequalities verified.')

def check_loads():
    """Section 10-12 rational estimates. All decimal inputs are Fractions."""
    k,b,t,c = map(F,('1.128','.57','1.414','1.25'))
    check(t*t < 2 and k*k*2*C[1]**2 < 4*S2)
    check(k*b+(k-1)*t*c > F('.865'))
    check((k-1)*(F('.75')*c+2*t/3) > F('.24'))
    check(k*b+(k-1)*(t+F('.5'))*(c+b/2) > 1)
    h,e = F(1,4), F('.354')
    check(8*e*e > 1)
    y = 2+F('.75')*h
    check(y-2/y-2*h-1/(c+2*h/3) > e*(F('.27')-F('.24')*t*h))
    for h,values in [(F(1,4),(1982,2443,2823)),(1,(1948,2319,2645))]:
        x = F('1.254')+h
        for j,w in enumerate(values,2):
            x += 1/x
            check(x-3*F(h)/4 < F(w,1000) and w*w < 2*j*1000**2)
            if h==1 and j<4:
                check(x < (F('2.7') if j==2 else F('3.07')))
    for x,B,out in [('2.254','1','1.84'), ('1.588','1','1.73'),
                    ('2.7','1.84','2.64'), ('3.07','2.64','3.46')]:
        x,B,out = map(F,(x,B,out))
        check(1+B-B/(x*(x+B*e)) < out)
    # Identity by interpolation at 26 distinct positive integers.
    coeff = [-288,-672,976,8688,24536,44936,61132,65228,
             55758,38338,20962,8868,2745,558,54]
    for t in range(1,27):
        u,v = t,1
        for j in range(2):
            w = u*u+2*u*v+2*v*v
            u,v = t*v*w+u**3,v*w
        w = u*u+2*u*v+2*v*v
        p = t*w-2*u*(u+v)
        q = 1
        for j in range(1,7):
            q = j*q+(3*t)**j
        check((3*t)**6*t*w-p*q == 144*t**7*sum(a*t**i for i,a in enumerate(coeff)))
    print('Overload estimates and polynomial identity verified.')

def main():
    check_upper()
    check_loads()
    lim = band(0,0)[2]
    check(9935071743*S < lim[0]*10**10 <= lim[1]*10**10 < 9935071744*S,lim)
    print('Scaled enclosure for the limiting G=2 ratio:', lim, 'scale',S)
    check_small_h(lim)
    ranges = [(n,n) for n in range(1,400)]
    n = 400
    while n < 10**6:
        m = min(10**6,n+n//100)
        ranges.append((m,n))
        n = m
    ranges.append((0,10**6))
    margins = [S]*4
    for low,high in ranges:
        r = band(low,high)
        diffs = [r[2][0]-lim[1] if low else S,
                 S-r[2][1] if high != 1 else S, r[3][0]-S,
                 min(r[g+1][0]-r[g][1] for g in range(2,25))]
        check(min(diffs)>0,low,high,diffs)
        margins = list(map(min,zip(margins,diffs)))
    print('Passed',len(ranges),'bands. Minimum scaled gaps:',margins)

if __name__=='__main__':
    main()
