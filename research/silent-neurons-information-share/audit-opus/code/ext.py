from mpmath import *
import random
def rr(f,r):
    a=(1-f)*log((1-f)/(1-r)) if f<1 else mpf(0); b=f*log(f/r) if f>0 else mpf(0)
    return (a+f-r)/(a+b)
for r,m,M in ((.2,.1,.4),(.2,.15,.25),(.05,.02,.2)): print(r,m,M,nstr(rr(mpf(m),mpf(r)),6),nstr(rr(mpf(M),mpf(r)),6), "global",nstr(1+r/log(1-mpf(r)),6),nstr((1-r)/-log(mpf(r)),6))
# counts: p0,p1,p2; upper bound with rho=1-p0
rng=random.Random(5); lowest=9
for _ in range(20000):
    n=rng.randint(2,5); k=rng.randint(3,5); J=[[rng.random()**rng.choice([1,8]) for _ in range(n)] for _ in range(k)]; t=sum(map(sum,J)); J=[[x/t for x in row] for row in J]
    P=[sum(c) for c in zip(*J)]; R=[sum(row) for row in J]
    D=[sum(x*log(x/(p*q)) for x,p in zip(row,P)) for row,q in zip(J,R)]; s=D[0]/sum(D); r=1-R[0]
    assert s<(1-r)/-log(r)+1e-12; lowest=min(lowest,s/(1+r/log(1-r)))
print("counts: upper ok; min share/lower const",nstr(lowest,5))
