"""Exact finite tests and certified dyadic enclosures. Python standard library only."""
from fractions import Fraction as F
from math import comb, isqrt

def check(ok, *case):
    if not ok:
        raise ArithmeticError(case)

def direct(D,N):
    """Compute coefficients of 2^N P from the state definition."""
    A = [0]*(N+1)
    sigma = (-1)**(N//D+1)
    for j in range(N+1):
        weight = comb(N,j)*(-1)**(comb(j,D//2+1)%2)
        last, current = 0,1
        for m in range(N+1):
            A[m] += weight*current
            if m != N:
                u = (N-2*j)*current-(N-m+1)*last
                last, current = current, u//(m+1)
    return [v*sigma**m for m,v in enumerate(A)]

def spectral(D,N):
    """Cyclotomic trace in Z[X]/(X^(D/2)+1), adapted from base/checks/spectral.py."""
    def step(poly,sign):
        left = [-poly[-1]]+poly[:-1]
        right = poly[1:]+[-poly[0]]
        return [2*y+sign*(x+z) for x,y,z in zip(left,poly,right)]
    A = [0]*(N+1)
    A[0] = A[N] = 2**(N-1)
    plus = [[1]+[0]*(D//2-1)]
    for _ in range(N//2-1):
        plus.append(step(plus[-1],1))
    for v in range(N//2):
        poly = plus[N//2-1-v]
        for _ in range(v):
            poly = step(poly,-1)
        A[2*v+1] = 2*(-1)**v*comb(N,2*v+1)*poly[0]
    return A

def bracket(A,bits):
    """Bracket the first positive stationary root, then the overlap."""
    n = len(A)-1
    T = 2**bits
    # 2^N times the polynomial (1+z^2)P'-NzP
    deriv = [(j+1)*A[j+1] - (n-j+1)*A[j-1] if j else A[1] for j in range(n)] + [-A[n-1]]
    def evaluate(coeffs,z):
        # Homogeneous evaluation at (z,T) with T a power of 2.
        y = coeffs[-1]
        for k,a in enumerate(reversed(coeffs[:-1]),1):
            y = y*z + (a << (bits*k))
        return y
    # Check coefficient identity against differentiating and multiplying separately.
    diff = [(j+1)*A[j+1] for j in range(n)]
    test = diff+[0,0]
    for i,c in enumerate(diff):
        test[i+2] += c
    for i,c in enumerate(A):
        test[i+1] -= n*c
    check(test == deriv+[0], n, 'stationary polynomial')
    lo,hi = 0,isqrt(9*T*T//(16*n))
    check(evaluate(deriv,lo)>0 and evaluate(deriv,hi)<0, n,'bracket')
    while hi-lo > 1:
        mid = (lo+hi)//2
        if evaluate(deriv,mid)>0:
            lo = mid
        else:
            hi = mid
    check(evaluate(deriv,lo)>0 and evaluate(deriv,hi)<=0, n,'bisect')
    low = F(evaluate(A,lo),2**n*(T*T+lo*lo)**(n//2))
    high = low+F(n,T)
    return (F(lo,T),F(hi,T)), (low,high)

def leading(r,n,bits):
    # Half-angle formula applied r-2 times to cos(pi/2) = 0.
    T = 2**bits
    l = h = 0
    for _ in range(r-2):
        l = isqrt((T+l)*T//2)
        h = isqrt((T+h)*T//2)+1
    return tuple(F(4*n,4**r)*F(T+j,2*T)**(n-2) for j in (l,h))

def interval_display(I,places):
    lo,hi = I
    scale=10**places
    def show(a):
        return str(a//scale)+'.'+str(a%scale).zfill(places)
    return '['+show(lo*scale//1)+', '+show(-(-hi*scale//1))+']'

def run(D,n,bits=96):
    A = direct(D,n)
    check(A==spectral(D,n), D,n,'spectral')
    check(all(A[j]==(-1)**j*A[n-j] for j in range(n+1)),D,n,'inversion')
    check(sum(F(c*c,comb(n,m)) for m,c in enumerate(A))==4**n,D,n,'norm')
    Z,M = bracket(A,bits)
    diff = (M[0]-F(1,2),M[1]-F(1,2))
    cap = F(A[1]**2,n*4**n)
    check(0 < diff[0] < diff[1] < cap,D,n,'gain bounds')
    l,h = leading(D.bit_length()-1,n,bits)
    ratio = (diff[0]/h,diff[1]/l)
    return Z,M,ratio

if __name__ == '__main__':
    demo = {(16,16),(16,64),(16,128),(16,256),(16,512),(32,32),(32,256),(64,64),(512,512)}
    states = entries = 0
    for r in range(4,10):
        D=2**r
        for n in range(D,513,D):
            z,m,a = run(D,n)
            states += 1
            entries += n+1
            if (D,n) in demo:
                print(D,n,'z*',interval_display(z,14),'M',interval_display(m,14),
                      'gain/leading',interval_display(a,12),flush=True)
    print('PASS states, coefficients:',states,entries)
