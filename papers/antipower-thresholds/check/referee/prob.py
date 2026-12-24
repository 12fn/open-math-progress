import random, math
from math import ceil, log, exp
random.seed(7)
def clean(r,x,y): 
    f=[math.floor(x+i*y) for i in range(r+1)]; return f,[i for i in range(r) if f[i]==f[i+1]]
# (A) per-cell survival: Monte Carlo vs exp(-g(g-M)/(2pM)); group sizes <=M; t vs ry
worst=0
for _ in range(400):
    r=random.randint(8,60);p=random.randint(2,r-2);q=random.randint(2,r-1)
    y=random.random()*q/r;x=random.random()*(q-r*y)
    f,c=clean(r,x,y);t=r-len(c);g=len(c)
    seams=f[r]-f[0]; assert t==seams<=q-1
    if g>p or t<2: continue
    M=ceil(r/(t-1)); assert r*y>t-1
    from collections import Counter
    assert max(Counter(f[i] for i in c).values())<=M
    d=random.randrange(p);N=3000;s=0
    for _ in range(N):
        a=[random.randrange(p) for _ in range(q)]
        v=[(i*d+a[f[i]])%p for i in c]; s+=len(set(v))==len(v)
    b=min(1,exp(-g*(g-M)/(2*p*M))); worst=max(worst,s/N-b)
    assert s/N<=b+4*math.sqrt(b*(1-b)/N)+2e-3,(r,p,q,s/N,b)
print("A ok, worst excess",worst)
# (B) union count < r^6
for r in range(6,400): assert (r+1)**4*(r-2)<r**6
from fractions import Fraction
for r in range(6,40):
    S={Fraction(a,d) for d in range(1,r+1) for a in range(d+1)}; assert len(S)-1<=(r+1)**2
print("B ok")
# (C) the best slope pq from the criterion (5) of Proposition 8
def ok(r,p,q):
    for t in range(max(2,r-p),q):
        g=r-t;M=ceil(r/(t-1))
        if g*(g-M)<12*p*M*log(r): return False
    return True
def bestq(r,p):
    q=max(2,r-p)
    while q+1<=r-1:
        t=q; g=r-t;M=ceil(r/(t-1)) if t>1 else 10**9
        if t>=r-p and g*(g-M)<12*p*M*log(r): break
        q+=1
    return q
for r in (100,200,300,400,600,1000,2000,5000,10000):
    b=max(((p*bestq(r,p),p) for p in range(2,r-1,max(1,r//300))));print(r,b,b[0]/r**2,(1-b[0]/r**2)*math.sqrt(r/log(r)))
# (D) asymptotic choice: when does it satisfy (5)?
for r in (10**4,3*10**4,10**5,10**6):
    p=r-ceil(256*log(r));q=r-ceil(10*math.sqrt(r*log(r)))
    print("asym",r,p,q, ok(r,p,q) if min(p,q)>1 else None, p*q/r**2)
# (E) actual random phases at a p, q allowed by (5)
r=1000;b=max(((p*bestq(r,p),p) for p in range(2,r-1)));p=b[1];q=b[0]//p;print("E",r,p,q,b[0]/r**2)
a=[random.randrange(p) for _ in range(q)];bad=0;n=0
for _ in range(150):
    y=(1-random.random()**3)*q/r if random.random()<.5 else random.random()*q/r;x=random.random()*(q-r*y);f,c=clean(r,x,y)
    for d in range(p):
        n+=1; bad+=len({(i*d+a[f[i]])%p for i in c})==len(c)
print("E samples",n,"bad",bad)
# (F) constants of Section 6 and Theorem 17
for r in range(4,200):
    B=r*(r-1)//2;T=4*r**4;C=2*r*(B+1)
    assert r*(2*(r-1)*B+1)<=T and r*r<=T
    p=r-2;b=max(x for x in range(2*r**3+1,2*r**3+1+p) if x%p==1%p);assert (p+1)*b<=T and b<T
    A=2*r**3; b=min(x for x in range(1,A) if x%p==1%p and r*x>=A+2);E=r*b-A;assert 2<=E<=r*p+1 and b-E>=p
    if r>=6:
        P=r-3
        for k in list(range(2,60))+[10**3,10**6,10**9]:
            H=-(-(r-1)*P*k//(r+1))+T+C+r*r+2;n=(r+1)*H
            assert n>=2*(r-2)*k+T and H-C>=T and (r-1)*(P*k-H+C)<2*H and H+r*(C+1+r*r)<2*H and H-C-1-r*r>0
print("F ok")
