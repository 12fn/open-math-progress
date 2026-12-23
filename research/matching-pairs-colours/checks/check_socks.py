"""Attacks the socks theorem.
A) exact rational arithmetic straight from the paper's formula (3): for random p, brute-force D(p) as the max over ALL
   colour sets S, and compare with the claimed bound f_n(c), c^2=A/B, for every set S (not only the best one).
   f_n(c) is evaluated by the finite sum in the unnormalised weights (c, 1/sqrt n,...), at 60 digits.
B) independent: exact draw-by-draw Markov chain for Y, checked equal to formula (3).
C) concavity claim: g''<0 for g=(M/2)^(-1/2)-1-c^2, and the intermediate inequalities, on a grid of (n,c).
usage: check_socks.py trials seed"""
import sys,random,itertools
from fractions import Fraction as F
from functools import lru_cache
import mpmath as mp
mp.mp.dps=60
def Yformula(p):
    out=[]
    for i in range(len(p)):
        e=[F(1)]
        for j,q in enumerate(p):
            if j!=i:
                e=e+[F(0)]
                for k in range(len(e)-1,0,-1): e[k]+=q*e[k-1]
        f=1; t=F(0)
        for k,x in enumerate(e): f*=(k+1); t+=f*x
        out.append(p[i]**2*t)
    return out
def Ychain(p):
    n=len(p)
    @lru_cache(None)
    def g(m):
        v=[F(0)]*n
        for i in range(n):
            if m>>i&1: v[i]+=p[i]
            else:
                w=g(m|1<<i)
                for k in range(n): v[k]+=p[i]*w[k]
        return v
    return g(0)
@lru_cache(None)
def fn(n,c2):                       # f_n at c^2=c2 : p(n,x) with x sqrt(n)/(1-x)=c
    c=mp.sqrt(mp.mpf(c2.numerator)/c2.denominator); x=c/(c+mp.sqrt(n))
    y=(1-x)/n; s=mp.mpf(0); term=mp.mpf(1)
    for k in range(n+1):
        s+=term; term*=mp.mpf((k+2)*(n-k))/(k+1)*y
    return x*x/(x*x+n*y*y)-x*x*s
if __name__=="__main__":
    T,seed=int(sys.argv[1]),int(sys.argv[2]); r=random.Random(seed); mg=mp.inf; cnt=0; best={}
    for tr in range(T):
        N=r.randint(2,7); st=r.choice([0,1,2,3])
        if st==0: w=[r.randint(0,30) for _ in range(N)]
        elif st==1: w=[r.randint(1,40)**2 for _ in range(N)]
        elif st==2: a,b,c=(r.randint(1,40) for _ in range(3)); w=[r.choice([a,b,c]) for _ in range(N)]
        else: w=[r.randint(20,400)]+[100+r.randint(-2,2) for _ in range(N-1)]
        if sum(x>0 for x in w)<2: continue
        p=[F(x,sum(w)) for x in w]; Y=Yformula(p); assert sum(Y)==1
        if N<=5: assert Y==Ychain(p)
        s2=sum(x*x for x in p); d=[x*x/s2-y for x,y in zip(p,Y)]; D=sum(abs(x) for x in d)/2
        assert D==max(sum(d[i] for i in S) for k in range(N+1) for S in itertools.combinations(range(N),k))
        for k in range(1,N):
            for S in itertools.combinations(range(N),k):
                A=sum(p[i]**2 for i in S); B=s2-A
                if A==0 or B==0: continue
                v=sum(d[i] for i in S); g=fn(N-1,A/B)-mp.mpf(v.numerator)/v.denominator
                if len(set(p))>1 or k>1: mg=min(mg,g)
                assert g>-mp.mpf(10)**-50,(p,S,g); cnt+=1
        best[N]=max(best.get(N,0),float(D))
    print("sets tested",cnt,"min gap",mp.nstr(mg,5),"largest D by #colours",dict(sorted(best.items())))
    mp.mp.dps=25; worst=-9; wk=9; wr=0
    for nu in [mp.mpf(0)]+[1/mp.sqrt(n) for n in (1,2,3,4,6,10,30,100,1000)]:
        V=(lambda t:t*t/2) if nu==0 else (lambda t:t/nu-(1/nu**2-1)*mp.log(1+nu*t))
        for c in map(mp.mpf,['0','.01','.1','.3','.7','1','1.5','2.5','4','8','20','100']):
            pts=[0,mp.mpf(1)/(1+c),4/(1+c),10/(1+c),30/(1+c),100/(1+c)]
            m=[mp.quad(lambda t:t**k*mp.exp(-c*t-V(t)),pts) for k in (3,4,5)]
            R=m[0]/2; mu=m[1]/m[0]; var=m[2]/m[0]-mu**2; g2=(mu*mu/4-var/2)/mp.sqrt(R)-2
            worst=max(worst,g2); wk=min(wk,var/mu**2); wr=max(wr,mu*mu/mp.sqrt(R))
    print("max g''",mp.nstr(worst,8),"(claimed <= sqrt3-2 =",mp.nstr(mp.sqrt(3)-2,8),") min Var/mean^2",mp.nstr(wk,6),"(claimed >=1/8) max mu^2/sqrt r",mp.nstr(wr,8),"(claimed <=16/sqrt3)",mp.nstr(16/mp.sqrt(3),8))
    tops=[max(fn(n,F(k,200)) for k in range(1,1200)) for n in (1,2,9)]
    print("table check n=1,2,9:",[mp.nstr(z,12) for z in tops]); assert all(abs(z-w)<1e-6 for z,w in zip(tops,(.0608468,.0842942,.1285222)))
