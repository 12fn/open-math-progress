
from fractions import Fraction as F
from mpmath import mpf
from ref_definition import surv
print("avg-mean counterexample k:",surv(F(1,2),2,1,2,0)[1], "TU/BU for x=1,m=1,n=2")
def q(T,B,a):
    lo,hi=F(-1),F(1)
    for _ in range(30):
        m=(lo+hi)/2; lo,hi=(m,hi) if surv(m,*T,*B)[0]>a else (lo,m)
    return float(hi)
n=26; a=mpf(1)/40; wU=wG=0; g=0
for m in range(n+1):
    for x in range(m+1):
        pU=surv(F(0),1,0,x+1,m-x)[0]
        gg=q((m+1,n-m),(x+1,m-x),a); uu=gg if pU>a else q((m,n-m+1),(x+1,m-x),a)
        wU+=uu; wG+=gg; g=max(g,uu-gg)
N=(n+1)*(n+2)//2; print("mean two-sided widths",2*wU/N,2*wG/N,"max gain",g)
