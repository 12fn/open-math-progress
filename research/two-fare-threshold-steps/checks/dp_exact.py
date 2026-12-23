"""Program B. The dynamic programme straight from its definition, for V_n (not for differences, no gauge):
   V_n' = l1 (p1 + V_{n-1} - V_n) + l2 (p2 + V_{n-1} - V_n)^+,  V_n(0)=0, V_0=0,
in fixed point with BITS binary digits (Python integers), Taylor steps of order ORD, switching times by bisection.
Independent of gauge_dp.cpp: different unknown, different arithmetic, different event search."""
import sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as F
import numpy as np
BITS=320; ONE=1<<BITS; ORD=44
def set_precision(bits,order):
    """u is of size rho^n near the threshold; 320 bits / order 44 (truncation about 1e-83) suffice only while rho^n is well above that."""
    global BITS,ONE,ORD; BITS=bits; ONE=1<<bits; ORD=order
def fx(z): z=F(z); return (z.numerator<<BITS)//z.denominator
def run(l1,l2,p1,p2,N,keep=()):
    """returns T[1..N] as Fractions of 2^BITS and u-values {(time index m): [u_0..u_N] at T_m} for m in keep"""
    l1,l2,p1,p2=map(F,(l1,l2,p1,p2)); L=l1+l2
    h=fx(F(1,4)/L); V=np.array([0]*(N+1),dtype=object); t=0; m=0; T=[0]; U={}
    a1,b1=l1.numerator,l1.denominator; a2,b2=l2.numerator,l2.denominator
    P1=fx(p1); P2=fx(p2)
    while m<N:
        C=[V.copy()]
        for k in range(ORD):
            c=C[-1]; D=c[1:]-c[:-1]
            g1=-D; g2=-D
            if k==0: g1=g1+P1; g2=g2+P2
            r=(g1*a1)//b1
            s=(g2*a2)//b2; s[:m]=0              # with n<=m units left the low fare is refused
            n=np.empty(N+1,dtype=object); n[0]=0; n[1:]=(r+s)//(k+1); C.append(n)
        def ev(n,z):
            s=0
            for k in range(ORD,-1,-1): s=((s*z)>>BITS)+C[k][n]
            return s
        def u(n,z): return P2-(ev(n,z)-ev(n-1,z))
        # all states n>m must still accept, all n<=m must still refuse, at the end of the step
        z=h; hit=False
        if u(m+1,h)<0:
            lo,hi=0,h
            for _ in range(BITS//2+20):
                mid=(lo+hi)>>1
                if u(m+1,mid)>=0: lo=mid
                else: hi=mid
            z=lo; hit=True
        W=np.array([0]*(N+1),dtype=object)
        for k in range(ORD,-1,-1): W=((W*z)>>BITS)+C[k]
        V=W; t+=z
        if hit:
            m+=1; T.append(t)
            d=P2-(V[1:]-V[:-1])
            assert all(v<0 for v in d[:m-1]) and all(v>0 for v in d[m:]), "threshold structure violated"
            assert all(d[i]<=d[i+1]+(1<<50) for i in range(N-1)), "V not concave in n"   # slack 2^50 units of 2^-BITS for rounding; true gaps can be smaller than one unit
            if m in keep: U[m]=[P2-P1]+list(d)
    return T,U
if __name__=="__main__":
    a=sys.argv[1:]; T,_=run(*a[:4],int(a[4]))
    for n in range(1,len(T)): print(n,"%.18f"%(T[n]/ONE))
