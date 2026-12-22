# referee: own Sturm (exact Fractions-free, primitive parts), plus numeric roots by mpmath, plus log-concavity, plus certificate
from math import gcd
from functools import reduce
import mpmath as mp
def prim(p):
    g=reduce(gcd,p,0); return [x//g for x in p]
def negrem(a,b): # high-first ints; returns -(a mod b) up to positive factor
    a=a[:]
    s=1 if b[0]>0 else -1; L=abs(b[0])
    while len(a)>=len(b):
        f=a[0]*s; a=[x*L for x in a]
        for i,y in enumerate(b): a[i]-=f*y
        assert a[0]==0; a.pop(0)
    while a and a[0]==0:a.pop(0)
    return prim([-x for x in a]) if a else []
def realroots(p):
    d=len(p)-1; seq=[prim(p),prim([c*(d-i) for i,c in enumerate(p[:-1])])]
    while len(seq[-1])>1:
        r=negrem(seq[-2],seq[-1]); assert r,'repeated'; seq.append(r)
    sg=lambda x:(x>0)-(x<0)
    ch=lambda s:sum(a!=b for a,b in zip(s,s[1:]))
    return ch([sg(q[0])*(-1)**(len(q)-1) for q in seq])-ch([sg(q[0]) for q in seq])
assert realroots([1,0,1])==0 and realroots([1,0,-1])==2 and realroots([1,-6,11,-6])==3
rows={}
for l in open('rows_mine.txt'):
    a=list(map(int,l.split())); rows[a[0]]=a[1:]
df=1
for n in range(1,26):
    r=rows[n]; df*=2*n-1; assert sum(r)==df and r[0]==0 and all(x>0 for x in r[1:])
    lc=all(r[j]**2>r[j-1]*r[j+1] for j in range(2,n))
    hp=r[:0:-1]; rr=realroots(hp) if n>1 else 0
    mp.mp.dps=80; nr=''
    if n>=14:
        z=mp.polyroots(hp,maxsteps=2000,extraprec=2000); nz=[x for x in z if abs(x.imag)>mp.mpf(10)**-30]; nr=[mp.nstr(x,8) for x in nz if x.imag>0]; assert len(nz)==n-1-rr
    m=mp.mpf(sum(j*x for j,x in enumerate(r)))/df; va=mp.mpf(sum(j*j*x for j,x in enumerate(r)))/df-m*m
    print(n,'nonreal',n-1-rr,'slc',lc,nr,'mean-mu n',mp.nstr(m-(1-mp.log(2))*n,6),'var/n',mp.nstr(va/n,6))
P=rows[15][1:]; x=-32
p=sum(c*x**i for i,c in enumerate(P));p1=sum(i*c*x**(i-1) for i,c in enumerate(P) if i);p2=sum(i*(i-1)*c*x**(i-2) for i,c in enumerate(P) if i>1)
print(p,p1,p2,p1*p1-p*p2)
for n in(13,14): # sanity: Laguerre expr nonneg at -32 for real rooted rows
    P=rows[n][1:];p=sum(c*x**i for i,c in enumerate(P));p1=sum(i*c*x**(i-1) for i,c in enumerate(P) if i);p2=sum(i*(i-1)*c*x**(i-2) for i,c in enumerate(P) if i>1);print(n,p1*p1-p*p2>0)
