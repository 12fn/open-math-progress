"""Revert the distance equations directly, with no inverse trig derivatives."""
from fractions import Fraction as F
from math import comb
from algebra import P, names, zero, check, s,x,y,z,H,G,l,b,B,T

# s=sin(phi), G=d, t=G*T, l=lambda, b=p, y=X, z=Y, B=eta.
d = 1-s*s
Z = s+x
def div(v,n):
    return P({k:F(a,n) for k,a in v.items()})


def overG(v):
    i = names.index('G')
    assert all(k[i]>0 for k in v)
    return P({k[:i]+(k[i]-1,)+k[i+1:]:a for k,a in v.items()})


def trunc(v):
    return P({k:a for k,a in v.items() if k[names.index('T')]<=4})


def edge(e,order):
    C = e*s
    t = G*T
    h = l*t**order
    # Squared radii, and square of their product
    r = 1-(t*y-h)**2
    w = 1-(t*z+h)**2
    r2 = trunc(r*w)
    # Unknowns A = r_X r_Y and L = change in angle / c.
    # cos(alpha+c*L) = C cos(c*L)+c sin(c*L), sin(alpha)=-c.
    A,L = P(1),P(0)
    def lengths():
        u = trunc(L*L)
        co = 1-div(G*u,2)+div(G**2*trunc(u*u),24)
        si = G*L-div(G**2*trunc(L*u),6)
        return trunc(r+w-2*A*(C*co+si)+(H+t*(y-z))**2-(2-2*C+H**2))
    for j in range(1,5 if order==2 else 3):
        A += div((r2-A*A).coeff('T',j),2)*T**j
        L += div(overG(lengths().coeff('T',j)),2)*T**j
        check((A*A-r2).coeff('T',j))
        check(lengths().coeff('T',j))
    return L


def mean(v):
    # The moments are evaluated independently below by Laurent expansion.
    ix,iy = names.index('y'),names.index('z')
    m = {(0,0):1,(2,0):1,(0,2):1,(1,1):b,
         (4,0):div(3*B,2),(0,4):div(3*B,2),(3,1):div(3*B*b,2),
         (1,3):div(3*B*b,2),(2,2):div(B,2)+B*b**2}
    ans=P(0)
    for k,a in v.items():
        i,j=k[ix],k[iy]
        assert i+j<=4
        if (i+j)%2==0:
            ans += P({k[:ix]+(0,0)+k[iy+1:]:a})*m[i,j]
    return ans


def moments():
    # Odd n>=5. Extract the constant Fourier coefficient via binomial
    # products of (w+w^-1) and (w*v+w^-1*v^-1), v=exp(i*delta).
    for i in range(5):
        for j in range(5-i):
            moment = mean(y**i*z**j)
            for p in (-1,1): # even n, Y=p X
                check(moment.replace('b',p).replace('B',div(P(2),3))
                      - (p**j if (i+j)%2==0 else 0))
            m = P(0)
            for a in range(i+1):
                for h in range(j+1):
                    if 2*a+2*h!=i+j:
                        continue
                    # By conjugation the sum equals the sum of real parts.
                    harmonic = abs(2*h-j)
                    assert harmonic<=2
                    m += div(comb(i,a)*comb(j,h)*[P(1),b,2*b*b-1][harmonic],
                             2**((i+j)//2))
            check(m-moment.replace('B',1))
    print('OK  all wave moments through degree four, odd and even')


def critical(v,e):
    # Plug p=(x+e(1-e*x)b0)/Z with b0=(Z^2-x^2)/(1-x^2).
    # Cancel a linear factor first. Multiply through by
    # (Z(1+e*x))^2 * s^2 and replace H^2 by d*x/s.
    den = Z*(1+e*x)
    num = x*(1+e*x)+e*(Z**2-x**2)
    check(den-num-s*(1-e*Z))
    out=P(0)
    for k,c in v.items():
        i,j = k[names.index('b')], k[names.index('H')]
        assert i<=2 and j<=4
        key = list(k)
        key[names.index('b')]=0
        key[names.index('H')]=j%2
        out += (P({tuple(key):c})*num**i*den**(2-i)
                * (G*x)**(j//2)*s**(2-j//2))
    return out.replace('G',d)


def verify():
    ans = P(0)
    for e in [1,-1]:
        short = edge(e,1)
        long = edge(e,2)
        C = e*s
        check(mean(short.coeff('T',1)))
        check(mean(short.coeff('T',2))-G*(C-b+(C-1)*l**2)-C*H**2*(1-b))
        check(mean(long.coeff('T',1)))
        check(mean(long.coeff('T',3)))
        check(mean(long.coeff('T',2))-G*(C-b)-C*H**2*(1-b))
        ans -= e*critical(mean(long.coeff('T',4)),e)*(1-e*x)**2
    # L(T) = f(G*T)/G. The leading scale of the fourth coefficient
    # after the critical substitutions and denominator clearing is scale.
    scale = d**3*Z**2*(1-x**2)**2*s**2
    check(ans.coeff('l',2)+2*s*scale)
    check(ans.coeff('l',1)+4*H*s*(2+s*x)*d**2*Z**2*(1-x**2)*s**2)
    # Optimize the exact quadratic by adding its vertex increment.
    # -linear^2/(4*quadratic) at this scale, using H^2=d*x/s.
    bonus = 2*x*(2+s*x)**2*d**2*Z**2*s**2
    check(ans-ans.coeff('l',0)-ans.coeff('l',1)*l-ans.coeff('l',2)*l*l)
    rem = ans.coeff('l',0)
    check(rem-B*rem.coeff('B',1))
    poly = (16*s**2+(30*s-10*s**3+s**5)*x+(12-28*s**2-10*s**4)*x**2
            -(10*s+29*s**3+3*s**5)*x**3+(4-24*s**2-6*s**4)*x**4
            -(12*s+3*s**3)*x**5)
    check(2*(rem.coeff('B',1)+bonus)-poly*x*d**2*s**2)
    # Homogeneous lower certificate, indexed by exponent of X.
    vals=[0]*9
    for k,c in poly.items():
        i,j=k[names.index('s')],k[names.index('x')]
        assert 2<=i+j<=8
        if c>0 and i+j>2:
            continue
        for r in range(9-i-j):
            vals[j+r] += c*comb(8-i-j,r)
    assert vals==[16,116,354,608,674,512,260,80,12]
    print('OK  edge series, subcritical and critical closure, vertex and positive coefficients')


if __name__=='__main__':
    moments()
    verify()

