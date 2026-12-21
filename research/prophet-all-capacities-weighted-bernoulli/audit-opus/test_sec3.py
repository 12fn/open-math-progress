"""Direct check of proof.md §2 structure + §3 jackpot conditioning (3),(4),(5) for k=2..6,
non-rare high blocks, exact Fractions, my own DP."""
import random
from fractions import Fraction as Fr
from my_dp import online, prophet_layer
random.seed(5)
def step(V,w,p,k):
    return [V[0]]+[(1-p)*V[r]+p*max(V[r],w+V[r-1]) for r in range(1,k+1)]
def bern_law(ps,k):  # capped law of a Bernoulli sum
    L=[Fr(1)]+[Fr(0)]*k
    for p in ps:
        N=[Fr(0)]*(k+1)
        for c,q in enumerate(L):
            N[c]+=q*(1-p); N[min(k,c+1)]+=q*p
        L=N
    return L
def conv(a,b,k):
    c=[Fr(0)]*(k+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[min(k,i+j)]+=x*y
    return c
def BD(laws,k):  # operator form, exact
    a=[None,Fr(1)]+[Fr(0)]*(k-1); t=[None]*(k+1)
    for j in range(1,k):
        t[j]=a[j]; x=laws[j-1]
        a=a[:j+1]+[sum(x[s]*a[max(j,r-s)] for s in range(k+1)) for r in range(j+1,k+1)]
    t[k]=a[k]
    B=sum(t[1:]); S=[Fr(1)]+[Fr(0)]*k; D=1+k*t[k]
    for j in range(1,k):
        S=conv(S,laws[j-1],k); D+=(t[j]-t[j+1])*sum(i*s for i,s in enumerate(S))
    return B,D,t
rp=lambda: Fr(random.randint(1,11),12)
bad=0;cnt=0;minslack=None
for trial in range(250):
    k=random.randint(2,6)
    hp=[rp() for _ in range(random.randint(1,4))]
    q=1-eval('*'.join(str(1-p) for p in hp).replace('/','/')) if False else None
    prod=Fr(1)
    for p in hp: prod*=(1-p)
    q=1-prod; W=1/q
    V=[Fr(0)]*(k+1); chron=[]
    for p in reversed(hp): V=step(V,W,p,k); chron.append((W,p))
    lows=[]
    for j in range(1,k):
        ps=[rp() for _ in range(random.randint(0,3))]
        lows.append(ps)
        price=V[j]-V[j-1]
        for p in ps: V=step(V,price,p,k); chron.append((price,p))
    a=[V[r]-V[r-1] for r in range(1,k+1)]
    for _ in range(k): V=step(V,a[-1],Fr(1),k); chron.append((a[-1],Fr(1)))
    offers=list(reversed(chron))
    Vdp=online(offers,k); Pdp=prophet_layer(offers,k)
    # formula pieces
    laws=[bern_law(ps,k) for ps in lows]
    HL=bern_law(hp,k)
    # t from actual: start at b
    b=[None]+[sum(HL[h] for h in range(r,k+1))/q for r in range(1,k+1)]
    aa=b[:]; t=[None]*(k+1)
    for j in range(1,k):
        t[j]=aa[j]; x=laws[j-1]
        aa=aa[:j+1]+[sum(x[s]*aa[max(j,r-s)] for s in range(k+1)) for r in range(j+1,k+1)]
    t[k]=aa[k]
    A=sum(min(k,h)*HL[h] for h in range(k+1))/q
    d=lambda L: sum((k-i)*x for i,x in enumerate(L))
    S=[Fr(1)]+[Fr(0)]*k; P3=k+(1-q)*A
    for j in range(1,k):
        S=conv(S,laws[j-1],k); P3-=(t[j]-t[j+1])*d(conv(HL,S,k))
    ok1 = (Vdp==sum(t[1:])) and (Pdp==P3) and t[1]==1
    # mixture over first success
    sumB=Fr(0); sumD=Fr(0); lamtot=Fr(0)
    pre=Fr(1)
    for i,p in enumerate(hp):
        lam=pre*p/q; pre*=(1-p); lamtot+=lam
        R=bern_law(hp[i+1:],k)
        L1=conv(R,laws[0],k)
        Bi,Di,_=BD([L1]+laws[1:],k); sumB+=lam*Bi; sumD+=lam*Di
    ok2 = lamtot==1 and sumB==Vdp and sumD>=Pdp
    cnt+=1
    sl=sumD-Pdp
    if sl==0 and cnt<400: print("zero slack k",k,"hp",hp,"lows",[len(x) for x in lows],"q",q)
    minslack=sl if minslack is None else min(minslack,sl)
    if not(ok1 and ok2): bad+=1; print("FAIL",k,ok1,ok2,float(Vdp),float(sum(t[1:])),float(Pdp),float(P3),float(sumD))
print("sec3 instances",cnt,"failures",bad,"min slack sum(lam D_i)-P",float(minslack))
