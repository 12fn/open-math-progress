"""Attacks the shoes proof on small models, exact rational arithmetic.
A) alternating process solved exactly (absorbing chain) for random p; for every colour set S: Y(S) >= Y(x,beta), x=sqrt(A), beta=B/(1-x)^2
   (float for the right side, closed form); D(p,p) < l*.
B) closed form for Y(x,beta) against direct summation over (first special left, first special right).
C) merging inequality p^j q^m+q^j p^m <= z^j+z^m-z^(j+m), and the k-colour version with blanks by brute force enumeration.
D) Sidorenko step P(no match) >= (1-B)^(M M') by enumeration."""
import sys,random,itertools,math
from fractions import Fraction as F
from functools import lru_cache
r=random.Random(int(sys.argv[2])); T=int(sys.argv[1])
def alt(p):
    n=len(p)
    @lru_cache(None)
    def f(L,R,t):
        pl=sum(p[i] for i in range(n) if L>>i&1); pr=sum(p[i] for i in range(n) if R>>i&1)
        def step(side):
            A,B=(L,R) if side==0 else (R,L); v=[F(0)]*n
            for i in range(n):
                if B>>i&1: v[i]+=p[i]
                elif not A>>i&1:
                    w=f(L|1<<i,R,1) if side==0 else f(L,R|1<<i,0)
                    for k in range(n): v[k]+=p[i]*w[k]
            return v
        a,b=step(0),step(1); d=1-pl*pr
        return [((a[k]+pl*b[k]) if t==0 else (b[k]+pr*a[k]))/d for k in range(n)]
    return f(0,0,0)
def Ycf(x,be):
    q=1-x;b=1-be;s=0.;k=0
    while q**k>1e-18 and k<20000:
        bk=b**k if k else 1.; a=x+q*bk;u=q*bk; s+=x*q**k*((1+a)*a**k-(1+u)*u**k); k+=1
    return s
def Ydirect(x,be,N=90):
    q=1-x;b=1-be;s=0.
    for i in range(1,N):
        for j in range(1,N):
            if i<=j: Mo=j-1; base=i-1; ex=j-i       # match at right draw j: right non-specials j-1; left i-1 + Bin(j-i,q)
            else: Mo=i-1; base=j-1; ex=i-1-j
            s+=x*x*q**(i+j-2)*sum(math.comb(ex,h)*q**h*x**(ex-h)*b**(Mo*(base+h)) for h in range(ex+1))
    return s
for x,be in [(.5,.3),(.4,1.),(.6,.05),(.35,.6)]: assert abs(Ycf(x,be)-Ydirect(x,be))<1e-9,(x,be,Ycf(x,be),Ydirect(x,be))
print("closed form ok"); mg=9;mD=0;cnt=0
for _ in range(T):
    n=r.randint(2,6); st=r.randint(0,2)
    w=[r.randint(1,30)**r.choice([1,2]) for _ in range(n)] if st==0 else ([r.randint(5,60)]+[10]*(n-1) if st==1 else [r.choice([1,5,20]) for _ in range(n)])
    p=[F(a,sum(w)) for a in w]; y=alt(p); assert sum(y)==1; s2=sum(a*a for a in p)
    mD=max(mD,float(sum(abs(a*a/s2-b) for a,b in zip(p,y))/2))
    for k in range(1,n):
        for S in itertools.combinations(range(n),k):
            A=sum(p[i]**2 for i in S);B=s2-A;x=math.sqrt(A); g=float(sum(y[i] for i in S))-Ycf(x,float(B)/(1-x)**2)
            mg=min(mg,g);cnt+=1; assert g>-1e-12,(p,S,g)
print("sets",cnt,"min Y(S)-Y(x,beta)",mg,"max D(p,p)",mD)
g=9
for a in range(1,400):
    p=a/400;q=1-p;z=1-math.hypot(p,q)
    for j in range(1,25):
        for m in range(1,25): g=min(g,z**j+z**m-z**(j+m)-p**j*q**m-q**j*p**m)
print("two-colour merging min gap",g); g=9
for _ in range(150):
    n=r.randint(2,4);w=[r.randint(1,20) for _ in range(n)];p=[F(a,sum(w)) for a in w]; blank=r.randint(0,1)
    S=range(n-blank); a=math.sqrt(sum(p[i]**2 for i in S)); B=float(sum(p[i]**2 for i in S))
    for j,m in [(1,1),(1,3),(2,2),(2,3),(3,3)]:
        P=F(0)
        for L in itertools.product(range(n),repeat=j):
            seen={i for i in L if i in S}; pr=F(1)
            for i in L: pr*=p[i]
            P+=pr*(1-sum(p[i] for i in seen))**m
        P=float(P); g=min(g,(1-a)**j+(1-a)**m-(1-a)**(j+m)-P); assert P>=(1-B)**(j*m)-1e-12
print("k-colour merging min gap",g,"; Sidorenko step ok")
