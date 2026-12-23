# Own exact-type solver, written before opening the authors' programs.
# V_n' = sum_i lam_i (p_i - D_n)^+, D_n = V_n - V_{n-1}, V_n(0)=0, V_0=0 (so D_0 = p_1 formally, G(D_0)=0).
# Between threshold events the system is linear with constant coefficients: Taylor series, fixed-point integers,
# events located by Newton on the Taylor polynomial.
import numpy as np
from fractions import Fraction as Fr
import math
class DP:
    def __init__(s, lam, p, N, prec=400):
        s.lam=[Fr(z) for z in lam]; s.p=[Fr(z) for z in p]; s.N=N; s.P=prec; s.ONE=1<<prec
        assert all(s.p[i]>s.p[i+1] for i in range(len(p)-1)) and s.p[-1]>0
        s.k=len(p)
        den=1
        for z in s.lam: den=den*z.denominator//math.gcd(den,z.denominator)
        s.den=den; s.Lj=[int(sum(s.lam[:j+1])*den) for j in range(s.k)]   # L_j*den
        s.fp=[int(z*s.ONE) for z in s.p]
        s.D=np.array([s.fp[0]]+[0]*N,dtype=object)     # D_0=p1
        s.th=[0]*s.k     # s.th[j]=number of n>=1 with D_n>=p_j  (j>=1)
        s.t=0
        s.T=[[0] for _ in range(s.k)]
        s.h=Fr(1)/sum(s.lam)
        s.K=0
        z=1.0;K=0;lg=0.0
        while lg> -(prec+10)*math.log(2):
            K+=1; lg+=math.log(2)-math.log(K)
        s.K=K+2
    def taylor(s):
        N=s.N; reg=np.zeros(N+1,dtype=int)
        # fares accepted by n>=1: number of j with D_n<p_j
        m=np.arange(N+1)
        cnt=np.ones(N+1,dtype=int)
        for j in range(1,s.k): cnt+= (m>s.th[j])
        cnt[0]=1
        L=np.array([s.Lj[c-1] for c in cnt],dtype=object); L[0]=0
        C=[0]
        cum=[sum(int(s.lam[i]*s.den)*s.fp[i] for i in range(c)) for c in range(1,s.k+1)]
        c0=np.array([cum[c-1] for c in cnt],dtype=object); c0[0]=0
        s.L=L
        G=(c0-L*s.D)//s.den; G[0]=0
        c=[s.D.copy()]
        d=np.empty(N+1,dtype=object); d[0]=0; d[1:]=G[1:]-G[:-1]
        c.append(d)
        for k in range(1,s.K):
            LD=L*c[-1]
            e=np.empty(N+1,dtype=object); e[0]=0
            e[1:]=(LD[:-1]-LD[1:])//(s.den*(k+1))
            c.append(e)
        return c
    def ev(s,c,n,h):
        r=0
        for k in range(len(c)-1,-1,-1): r=((r*h)>>s.P)+c[k][n]
        return r
    def dv(s,c,n,h):
        r=0
        for k in range(len(c)-1,0,-1): r=((r*h)>>s.P)+k*c[k][n]
        return r
    def step(s):
        c=s.taylor(); h=int(s.h*s.ONE); best=None
        for j in range(1,s.k):
            n=s.th[j]+1
            if n>s.N: continue
            if s.ev(c,n,h)>=s.fp[j]:
                # bisection+Newton
                lo,hi=0,h
                for _ in range(30):
                    mid=(lo+hi)//2
                    if s.ev(c,n,mid)>=s.fp[j]: hi=mid
                    else: lo=mid
                x=hi
                for _ in range(9):
                    x=x-((s.ev(c,n,x)-s.fp[j])<<s.P)//s.dv(c,n,x)
                assert lo-(1<<20)<=x<=hi+(1<<20)
                if best is None or x<best[0]: best=(x,j,n)
        x=h if best is None else best[0]
        r=np.zeros(s.N+1,dtype=object)
        for k in range(len(c)-1,-1,-1): r=((r*x)>>s.P)+c[k]
        s.D=r; s.t+=x
        if best:
            s.th[best[1]]+=1; s.T[best[1]].append(s.t)
        return best
    def run(s,j=None,upto=None,hook=None):
        while any(s.th[i]<(upto or s.N) for i in ([j] if j else range(1,s.k))):
            b=s.step()
            if hook: hook(s,b)
        return s
    def f(s,x):  # to float
        return float(Fr(x,s.ONE))
