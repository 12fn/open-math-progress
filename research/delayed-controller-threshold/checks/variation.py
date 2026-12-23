"""How much P varies over one period (floating point, no proof uses it).
The table of explore_fixedpoint.py stops at a finite time t. Here the rest of the sum is added:
P(t) = b^-t [ phi(t) + log(phi'(t)/w)/(b-1) + b log(b)/(b-1)^2 ], up to a much smaller error,
because phi(t+1) = b phi(t) + log(phi'(t+1)/w) and phi'(t+k) is close to b^k phi'(t) for large t.
Variation = (largest - smallest value) / mean, 801 points per period. Two periods must agree."""
import sys, numpy as np
from explore_fixedpoint import run
if not __debug__: sys.exit("do not run with -O")
N=800
WANT={2:0.27,2.5:0.86,3:1.69,4:3.78,6:8.47,10:17.56}            # percent
for b,want in WANT.items():
    T=min(10,int(np.log(1e5)/np.log(b)))
    w,phi,_=run(b,N,T,3000); d=np.gradient(phi,1/N); out=[]
    for j in (T-3,T-2):
        t=np.arange(j*N,(j+1)*N+1)/N; s=slice(j*N,(j+1)*N+1)
        P=b**-t*(phi[s]+np.log(d[s]/w)/(b-1)+np.log(b)*b/(b-1)**2)
        assert abs(P[0]-P[-1])<2e-5, (b,j,P[0],P[-1])            # period 1
        out.append(100*(P.max()-P.min())/P.mean())
    print(f"b={b}: variation {out[0]:.3f} and {out[1]:.3f} percent in the periods from t={T-3} and t={T-2}")
    assert abs(out[0]-out[1])<0.02 and abs(out[1]-want)<0.011, (b,out,want)
print("all six variations agree with the values quoted on the page")
