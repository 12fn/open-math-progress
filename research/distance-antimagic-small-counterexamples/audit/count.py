# number of unlabelled graphs with pairwise different open neighbourhoods: M(E_+)=G, so M~(x)=Z_G(p_k = x^k - x^{2k})
from fractions import Fraction as F
from math import gcd,factorial
def partitions(n, top=None):  # as dictionaries part -> multiplicity (changed for this page: was a sympy function)
    top = n if top is None else top
    if n == 0: yield {}; return
    for part in range(min(n, top), 0, -1):
        for c in range(1, n // part + 1):
            for rest in partitions(n - c * part, part - 1): yield {part: c, **rest}
K=12
def mul(a,b):
    c=[F(0)]*(K+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y and i+j<=K: c[i+j]+=x*y
    return c
G=[0]*(K+1); M=[F(0)]*(K+1); M[0]=F(1); G[0]=1
for n in range(1,K+1):
    g=F(0)
    for p in partitions(n):
        z=1; e=0; it=list(p.items())
        for a,(l,c) in enumerate(it):
            z*=l**c*factorial(c); e+=c*(l//2)+l*c*(c-1)//2
            for l2,c2 in it[a+1:]: e+=gcd(l,l2)*c*c2
        w=F(2**e,z); g+=w
        pol=[F(0)]*(K+1); pol[0]=w
        for l,c in it:
            q=[F(0)]*(K+1)
            q[l]=F(1)
            if 2*l<=K:q[2*l]-=1
            for _ in range(c): pol=mul(pol,q)
        for i in range(K+1): M[i]+=pol[i]
    G[n]=int(g)
print('all graphs',G); print('distinct open nbhd',[int(x) for x in M], all(x.denominator==1 for x in M))
# connected: Euler inverse of twin-free, where at most one isolated vertex: M = (1+x)*exp(sum over connected with n>=2, distinct components may repeat)
a=[int(x) for x in M]
b=[0]*(K+1); b[0]=1
for i in range(1,K+1): b[i]=a[i]-b[i-1]   # remove factor (1+x)
c=[0]*(K+1); 
for n in range(1,K+1):
    s=sum(c[k]*b[n-k] for k in range(1,n)); c[n]=n*b[n]-s
conn=[0]*(K+1)
for n in range(1,K+1): conn[n]=(c[n]-sum(d*conn[d] for d in range(1,n) if n%d==0))//n
conn[1]=1
print('connected',conn[1:])
