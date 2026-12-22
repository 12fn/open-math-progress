"""Attack 3: does (1) really force b+1<=B(D) for every e>0 at every competitive level? Also side lengths in section 5."""
from math import isqrt,floor
B=lambda D:isqrt(12*D+9)-3; C=lambda s:(s*s+3)//12
n=comp=0; mn=99
for S in list(range(5,1601))+list(range(1601,60000,997)):
    lo=C(S-1)+1 if S>5 else 2; hi=C(S); st=max(1,(hi-lo)//25)
    for h in list(range(lo,hi,st))+[hi]:
        for d in range(1,S//220+3):
            s=S+d; top=B(C(s)-h)
            for e in range(1,d+1):
                X=C(s-e)-h+e*e+e//2       # T integer, so floor e/2
                b=4*e+B(X); n+=1
                if b>21*d: comp+=1; mn=min(mn,top-b); assert b+1<=top,(h,s,e,b,top)
print('pairs',n,'competitive',comp,'smallest B(D)-b',mn)
for s in range(18,5000):
    a,A,F=s//3,(s+1)//3,(s+2)//3; t=a+A-1-F; l=t//2; u=t-l
    assert min(l,A-1-l,a-1-u,u,A-1-u,a-1-l)>=s//6-1 and a*A-l*(l+1)//2-u*(u+1)//2==C(s) and l<=u
print('section 5 polygon facts ok')
fz=[0,0]
