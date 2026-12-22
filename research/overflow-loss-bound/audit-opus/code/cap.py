# is certify's interval arithmetic outward? compare with 40-digit values, own code
import random,certify as c
from mpmath import mp,mpf,sqrt,pi,quad,log1p,exp
mp.dps=40
S=c.S
def dd(N,A):
    w=mpf(1);s=w;t=mpf(0)
    for i in range(1,N+1):
        w*=(N-i+1)/A;s+=w;t+=i*w
        if w<mpf(10)**-45*s: break
    return t/s
assert c.C[0]<=sqrt(pi/2)*S<=c.C[1]
random.seed(4);bad=0;w=0
for _ in range(1500):
    n=random.choice([random.randint(1,30),random.randint(30,450),random.randint(400,20000)])
    g=random.randint(2,25);u=random.randint(S//2,7*S)
    h=1/sqrt(mpf(n));p=h*dd(n,(1+h*mpf(u)/S)/h**2)
    l,r=c.idle(n,u,g); 
    if not l<=p*S<=r: bad+=1;print('idle',n,g,u)
    w=max(w,r-l)
    if n*g<60000:
        m=n*g;t=mpf(1);s=mpf(1)
        for i in range(1,m+1):
            t*=mpf(m-i+1)/m;s+=t
            if t<mpf(10)**-45:break
        z=h*s;l,r=c.Z(g,n)
        if not l<=z*S<=r: bad+=1;print('Z',n,g)
print('bad',bad,'max idle width/S',w/S)
# bands: true ratios at interior N lie in enclosures
def ratios(n):
    A=mpf(n);o={}
    for g in range(1,26):
        d=dd(n,A);m=n*g;t=mpf(1);s=mpf(1)
        for i in range(1,m+1):
            t*=mpf(m-i+1)/m;s+=t
            if t<mpf(10)**-45:break
        o[g]=n/d/s;A+=d
    return o
# rebuild ranges & coverage
ranges=[(n,n) for n in range(1,400)];n=400
while n<10**6:
    m=min(10**6,n+n//100);ranges.append((m,n));n=m
ranges.append((0,10**6));print(len(ranges),max(m for m,_ in ranges))
cov=399
for m,n in ranges[399:-1]:
    assert n<=cov+1; cov=max(cov,m)
print('covered through',cov)
for (m,n) in [ranges[i] for i in (0,1,5,200,398,399,450,500,700,900)]+[ranges[-1]]:
    b=c.band(m,n)
    for k in ({m,n,(m+n)//2} if m else {10**6,3*10**6}):
        o=ratios(k)
        for g in range(2,26): assert b[g][0]<=o[g]*S<=b[g][1],(m,n,k,g)
print('band enclosure ok')
