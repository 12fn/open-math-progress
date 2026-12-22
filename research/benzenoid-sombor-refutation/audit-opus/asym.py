from math import isqrt,floor,sqrt
from fractions import Fraction
lam=11+2*sqrt(26); al1=lam/sqrt(lam*lam-1)-1
B=lambda D:isqrt(12*D+9)-3
C=lambda s:(s*s+3)//12
for S in [10**3,3*10**3,10**4,10**5,10**6,10**7]:
    lo=C(S-1)+1; hi=C(S); n=hi-lo+1; step=max(1,n//400); mx=0;mn=9;ds=set()
    for h in range(lo,hi+1,step):
        c=al1*S; w=int(8*S**(1/3))+5
        d=max(range(max(0,int(c)-w),int(c)+w),key=lambda d:B(C(S+d)-h)-lam*d); ds.add(d); r=abs(d-c)/S**(1/3); mx=max(mx,r)
    print(S,'pred',round(al1*S,2),'d range',min(ds),max(ds),'max|err|/S^(1/3)',round(mx,3), 'max|err|/S^(1/2)',round(mx*S**(-1/6),4))
