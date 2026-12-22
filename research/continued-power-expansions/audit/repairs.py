# Referee program: checks of two improvements, the factor s^2/2^(s+1) and the limit at the end point. s = alpha.
from mpmath import mp,mpf,findroot
import itertools
mp.dps=50
T=lambda a,x,s:(a+x)**(-s)
def J(d,s):
    lo,hi=mpf(0),mpf(1)
    for a in reversed(d): lo,hi=T(a,hi,s),T(a,lo,s)
    return hi-lo
# R1: for 0<s<=2 two steps contract by q(s)=s^2/2^(s+1)<=1/2
w=0
for i in range(1,201):
    s=mpf(i)/100; q=s*s/2**(s+1); assert q<=mpf(1)/2
    for d in itertools.product((1,2,5),repeat=6): 
        if i%20==0: w=max(w,J(d,s)/q**3)
    assert max(s*s*(y+y**(1-s))**(-s-1) for y in [1+mpf(j)/50 for j in range(500)])<=q+mpf(10)**-40
print('R1 ok; worst |J_6|/q^3 =',mp.nstr(w,6))
lam=lambda s:((s-1)**(s+1)/s**s)**((s-1)/s)
print('factor lambda near 1+:',[(str(s),mp.nstr(lam(mpf(s)),5),'q',mp.nstr(mpf(s)**2/2**(mpf(s)+1),5)) for s in ('1.0001','1.01','1.5','2')])
# R2: neutral point: |J_n| sqrt(n) -> 2 y0 sqrt(6/(s0^2-1)), Richardson on n=2^k
s0=findroot(lambda s:(s+1)*mp.log(s-1)-s*mp.log(s),4.14); y0=(s0-1)**(1/s0)
print('limit',mp.nstr(2*y0*mp.sqrt(6/(s0**2-1)),10)); mp.dps=30
for n in (1000,10000,100000,400000): print(n,mp.nstr(J([1]*n,s0)*mp.sqrt(n),10))
G=lambda x:T(1,T(1,x,s0),s0); w0=1/(s0-1); h=mpf('1e-6')
print('w0 fixed:',mp.nstr(T(1,w0,s0)-w0,3),' (w0+h-G)/h^3 =',mp.nstr((w0+h-G(w0+h))/h**3,8),' c =',mp.nstr((s0**2-1)/(6*y0**2),8))
