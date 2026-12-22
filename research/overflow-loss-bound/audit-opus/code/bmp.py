import certify as c
from fractions import Fraction as F
import math
# exact finite formula demo: C(rho)
def E(N,A):
    b=1.0
    for j in range(1,N+1): b=A*b/(j+A*b)
    return b
def R(N,G,r):
    lam=N*r;A=lam
    for _ in range(G-1): A=lam+A*E(N,A)
    w=1.;s=1.;t=0.
    for i in range(1,N+1): w*=(N-i+1)/A;s+=w;t+=i*w
    m=N*G;w=1.;S=1.;T=0.
    for i in range(1,m+1): w*=(m-i+1)/(G*lam);S+=w;T+=i*w
    return (G*(lam-N)+T/S)/(G*(lam-N+t/s))
for r in (1.5,2,3):
    b=R(2,3,r);cut=1/((b-1)*(r-1)**2)
    best=max((R(N,G,r),N,G) for G in range(1,201) for N in range(2,201) if N*G<=min(cut,400))
    print(r,'b',b,'cut',cut,'max in N*G<=400',best)
