"""Numbers for Theorem E of ../several-fares.md (tests, not proofs): k fares, RK4 with small step in 256-bit fixed point on D_n = V_n - V_{n-1}.
D_n' = sum_i lam_i [ (p_i - D_n)^+ - (p_i - D_{n-1})^+ ], D_n(0)=0, first bracket for n=1 minus nothing (V_0=0).
Threshold time of fare j with n units: first t with D_n(t) > p_j (linear interpolation). The step error is about h^2."""
import sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as F
from math import log
import numpy as np
BITS=256; ONE=1<<BITS
def run(lam,p,N,tmax,inv_h):
    lam=[F(z) for z in lam]; P=[(F(z).numerator<<BITS)//F(z).denominator for z in p]
    def g(D):
        s=np.zeros(N,dtype=object)
        for l,q in zip(lam,P): s=s+(np.maximum(q-D,0)*l.numerator)//l.denominator
        r=s.copy(); r[1:]=s[1:]-s[:-1]; return r
    D=np.array([0]*N,dtype=object); T=[[None]*N for _ in p]
    for k in range(int(tmax*inv_h)):
        k1=g(D);k2=g(D+k1//(2*inv_h));k3=g(D+k2//(2*inv_h));k4=g(D+k3//inv_h); E=D+(k1+2*k2+2*k3+k4)//(6*inv_h)
        for j,q in enumerate(P):
            for n in np.nonzero((D<=q)&(E>q))[0]:
                T[j][n]=(k+float(F(int(q-D[n]),int(E[n]-D[n]))))/inv_h
        D=E
    return T
T=run([1,1],[2,1],30,21,400); assert abs(T[1][9]-6.9088096)<2e-3,T[1][9]    # two fares: agrees with programs A, B
for lam,p in (([1,1,1],[4,2,1]),([1,1,1],[10,9,1]),([1,2,F(1,2)],[3,2,1])):
    T=run(lam,p,60,max(2,60/float(lam[0]))*1.05,400); c=0
    for j in range(len(p)):
        c+=float(lam[j])
        if j:
            lim=log(c/(c-float(lam[j])))/float(lam[j]); w=[T[j][n]-T[j][n-1] for n in (20,40,59) if T[j][n]]
            print([str(z) for z in lam],p,"fare",j+1,"limit of Theorem E %.5f"%lim,"widths at n=21,41,60:",["%.6f"%z for z in w])
            assert abs(w[-1]-lim)<.02
