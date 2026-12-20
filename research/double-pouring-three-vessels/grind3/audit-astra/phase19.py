"""A direct test of the missing label in proof.md 2643-2662.
This is a solution to the relaxed tests, NOT a legal path to a tie."""
from fractions import Fraction as F
from math import isqrt
from small import residual

e,K,t=14,42,17
M=e+K;U=2**M
q=24629050462213
assert all(q%p for p in range(2,isqrt(q)+1))
n=2**e*q
nu=F(n,U)
beta=F(5,14)+F(41,672*2**t)
b=int(beta*n)
assert M>=2*e+15 and t==e+3 and e%3==2
assert F(55999,10000)<=nu<F(28,5) and beta*nu>2
assert 28*2**K-5*q>=41943040 and residual(n,M)
assert q*pow(2,-K,3)%3!=2
for k in (t+1,t+2):
    T=2**k;J=U//T
    mprime=int(T*beta)+1
    assert mprime==2**(k-t)*((int(2**t*beta))+F(1,2))
    for label in (2,3):
        m=mprime-int(label==3)
        rho=-1 if label==2 else 1
        W=T*b-mprime*n+J*(mprime+rho)
        assert 0<=m<T and 0<=W<=T*(J-1)
        theta=(T*(beta*n-b)+W)/(T*J)
        assert theta==beta+(T*beta-mprime)*(nu-F(1,T))+F(rho,T)
        assert 0<=theta<F(3,10)
        y=T*b-m*(n-J)-W
        assert (y if label==2 else n-J-y)==J
        z=(W&-W).bit_length()-1
        assert z==k-4
        # Consequence of the rank bound, using the weaker m inequality.
        low=(m>>z)<<z
        assert low>=5*T//16
        assert F((J-(1<<z))*low,T*J)>F(3,10)
        print('k',k,'label',label,'m',m,'W',W,'theta',theta,'ord2',z)

# A genuine tie-free prefix where y, rather than the third label, is
# small with one step still available. This only illustrates why the
# label distinction cannot be inferred from angular size.
k=t+1;T=2**k;j=M-k-1;J=2**j
m=int(T*beta)+1
p=(T*b-m*(n-J)-1)//T
assert 0<=p<J
x,y,z=1,b,n-1-b
def untied():
    assert min(x,y,z)>0 and x+y+z==n and len({x,y,z})==3
untied()
for i in range(j):
    assert x<min(y,z)
    if (p>>i)&1:y-=x
    else:z-=x
    x*=2
    untied()
observed=0
for _ in range(k):
    assert x<min(y,z)
    observed=2*observed+int(y>z)
    if y<z:y,z=2*y,z-y
    else:y,z=y-z,2*z
    untied()
assert observed==m and y<x<z and x==J
print('Legal prefix',j,k,'mask',p,'terminal',x,y,z,'m',observed)
