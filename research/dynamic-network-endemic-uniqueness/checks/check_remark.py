# Remark after Theorem 3 (proof.md section 4): for gamma > 0 the majorant A~(k) (p = 1, x0 = xf, same k) can have spectral radius > 1 at R0 = 1. n = 2, exact sums of exponentials. Refuses -O.
import sys
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as Fr
from math import sqrt
def cv(f,q): o={};[o.__setitem__(l,o.get(l,0)+c/(q-l)) or o.__setitem__(q,o.get(q,0)-c/(q-l)) for l,c in f.items()];return o   # f * e^{-q.}
def ml(f,g):
    o={}
    for l,c in f.items():
        for u,d in g.items(): o[l+u]=o.get(l+u,0)+c*d
    return o
I=lambda f:sum(c/(1+l) for l,c in f.items())             # int e^{-a} f
def A(r,z,g,b,k,n=2):                                     # section 1 with p = 1; z = sigma, g = gamma
    s=1+z;D=r+s;F=(s+1)/(s+1+r);rho=r/F;x0={Fr(0):s/D,D:r/D};eta=cv(x0,s+k);w=b/(1+g+D);om={l:w*(n-1)*c for l,c in x0.items()};om[Fr(0)]+=w*s*n/(1+g)
    U=cv(x0,s+b+g);V=cv(eta,s+b+g);c=(n-1)*b*rho*(s+1+2*k);return rho*I(ml(om,U)),rho*I(ml(om,V)),c*I(ml(eta,U)),c*I(ml(eta,V))
def sr(M): a,b,c,d=map(float,M);return (a+d)/2+sqrt((a-d)**2/4+b*c)
r,z,g=Fr(9100),Fr(25,10000),Fr(3874,1000);lo,hi=Fr(1),Fr(100)
for _ in range(50):
    mid=Fr(round((lo+hi)/2*2**60),2**60)
    if sr(A(r,z,g,mid,Fr(0)))<1: lo=mid
    else: hi=mid
b=lo;print('beta with R0 = 1: %.6f'%float(b));v=sr(A(r,z,g,b,b/100));print('spectral radius of A~(beta/100): %.6f'%v)
assert abs(float(b)-14.2945)<1e-4 and abs(v-1.00214)<5e-6
b=Fr(142,10);M=A(r,z,g,b,Fr(0));K=A(r,z,g,b,b/100);T,d=M[0]+M[3],M[0]*M[3]-M[1]*M[2];t_,e_=K[0]+K[3],K[0]*K[3]-K[1]*K[2]
assert T<2 and 1-T+d>0 and 1-t_+e_<0;print('exact, beta = 14.2: R0 < 1 and spectral radius of A~(beta/100) > 1');print('ALL PASS')
