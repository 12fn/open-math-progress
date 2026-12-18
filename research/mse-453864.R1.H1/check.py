def primerange(a,b):
    return [n for n in range(max(a,2),b) if all(n%d for d in range(2,int(n**.5)+1))]
from math import isqrt
def lucas(n):
    a,b=2,1
    for _ in range(n): a,b=b,a+b
    return a
bad=0;cnt=0
for p in primerange(3,20000):
    if p%20 in(3,7) and p%8==3:
        L=lucas((p+1)//4)%p
        sq = (L==0) or pow(L,(p-1)//2,p)==1
        for y in range(0,isqrt(2*p//5)+1):
            r=2*p-5*y*y; x=isqrt(r)
            if x*x==r:
                for yy in (y,-y):
                    h=(p-1)//2
                    rhs=((yy-h)%8==0) or ((yy+h)%8==0)
                    cnt+=1
                    if sq!=rhs: bad+=1; print("BAD",p,x,yy,L,sq,rhs)
print(cnt,bad)
