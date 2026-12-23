"""By the referee. All prime powers up to 200,000 by direct iteration, without the rule k(p^2) = p k(p)."""
from math import gcd
from fractions import Fraction as F
def k(n):
    if n==1:return 1
    a,b,i=0,1,0
    while 1:
        a,b=b,(a+b)%n;i+=1
        if a==0 and b==1:return i
print([ (n,k(n)) for n in (2,5,29,841,58,145,8410,290,14,3)], "8410=58*145",58*145==8410)
N=200000
spf=list(range(N+1))
for p in range(2,int(N**.5)+1):
    if spf[p]==p:
        for q in range(p*p,N+1,p):
            if spf[q]==q: spf[q]=p
K=[0,1]+[0]*(N-1)
pp=0
for n in range(2,N+1):
    p=spf[n];q=1;m=n
    while m%p==0:m//=p;q*=p
    if m==1: K[n]=k(n); pp+=1       # every prime power by direct iteration, no Wall assumption
    else: K[n]=K[q]*K[m]//gcd(K[q],K[m])
import random
for n in random.Random(1).sample(range(2,N),300): assert K[n]==k(n)
def p5(m):
    while m%5==0:m//=5
    return m==1
six=[n for n in range(1,N+1) if K[n]==6*n]
assert six==[n for n in range(1,N+1) if n%10==0 and n%4 and p5(n//2)]
vals=sorted({F(K[n],n) for n in range(1,N+1) if 3*n<K[n]},reverse=True)
print("n up to",N,"values above 3:",[str(x) for x in vals[:12]],"four:",[n for n in range(1,3000) if K[n]==4*n])
M=20000;cnt=[]
U=[n for n in range(2,M+1) if K[n]<n]
def lcm(a,b):return a//gcd(a,b)*b
B=2000000
cache={}
def Kbig(n):
    r=1
    m=n
    while m>1:
        if m<=N: r=lcm(r,K[m]);break
        p=2
        while p*p<=m and m%p:p+=1
        if m%p:p=m
        q=1
        while m%p==0:m//=p;q*=p
        if q not in cache: cache[q]=K[q] if q<=N else k(q)
        r=lcm(r,cache[q])
    return r
bad=[]
for i,m in enumerate(U):
    if m*m>B:break
    for n in U[i:]:
        if m*n>B:break
        if gcd(m,n)>1 and Kbig(m*n)>=m*n: bad.append((m*n,m,n,Kbig(m*n)))
bad.sort();print("products leaving U, mn<=2e6:",len(bad),bad[:8])
