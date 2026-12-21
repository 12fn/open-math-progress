"""Numerical check of the Banach-algebra norms claimed in proof.md 'Resolving the collision'
(sum of |coefficients| of power series in X,Y), truncated at degree 60 in each variable."""
import numpy as np
from scipy.signal import fftconvolve
N=61; g=1/32
def mul(a,b): return fftconvolve(a,b)[:N,:N] if False else np.array(_mul(a,b))
def _mul(a,b):
    out=np.zeros((N,N))
    for i in range(N):
        for j in range(N):
            if a[i,j]!=0: out[i:,j:]+=a[i,j]*b[:N-i,:N-j]
    return out
def mono(i,j,c=1.0):
    z=np.zeros((N,N)); z[i,j]=c; return z
one=mono(0,0)
X=mono(1,0); Y=mono(0,1)
M2=g/4*mul(X,mul(one-Y,one-Y))
al=g*mul(X,Y)
t=al-mul(al,al)
A2=one-al+mul(al,M2)-mul(M2,M2)
def binom_series(z,pw):  # (1-z)^pw
    out=one.copy(); term=one.copy(); c=1.0
    for k in range(1,80):
        c*= (pw-k+1)/k*(-1)
        term=mul(term,z)
        if np.abs(term).sum()<1e-30: break
        out+=c*term
    return out
invA=binom_series(one-A2,-0.5); k0=binom_series(t,0.5); invk0=binom_series(t,-0.5)
E=(one-mul(k0,invA))/2
n=lambda a: np.abs(a).sum()
print('||1-A^2||=%.5f (claim <= g+2g^2=%.5f)'%(n(one-A2),g+2*g*g))
print('||1/A||=%.5f ||1/k0||=%.5f (claim<1.018); ||1/A-1||=%.5f (<.018); ||k0-1||=%.5f (<.017); ||E||=%.5f (<.018)'%(n(invA),n(invk0),n(invA-one),n(k0-one),n(E)))
print('E constant term',E[0,0])
c=mul(mul(M2,M2),mul(invk0,invA))/4
# row sums: top rows: |E| + |M2/A| + |c|*(9+9) ; bottom rows: |E|+|M2/A|+|c/X|*9+|c|*9 (c/X has nonneg powers since M2^2 has X^2)
MA=mul(M2,invA)
top=n(E)+n(MA)+18*n(c); cX=c[1:,:]; bot=n(E)+n(MA)+9*n(cX)+9*n(c)
print('||J|| bound via majorant: top-rows %.5f, bottom-rows %.5f (claim < .07)'%(top,bot))
