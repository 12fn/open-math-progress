# exact arithmetic (logs) of the bounds actually proved, to check the limiting constants
from math import *
print("t0=2^18: t/(4log2 4t) =",2**18/(4*20),">512")
for e in (10,20,40,80,160,320,640):
    L=2.0**e; t=ceil(sqrt(1.5*L*log2(L))) if e<50 else sqrt(1.5*L*log2(L)); j=ceil(L/t) if e<50 else L/t
    a=log2(2*L+2)+t+j*log2((2*t+1)*(2*L+2)); print("lower L=2^%d  log2 a/sqrt(L log2 L)=%.4f (sqrt6=%.4f)"%(e,a/sqrt(L*log2(L)),sqrt(6)))
    x=a*log(2); y=L*log(2); print("    ratio y ln x/x^2 = %.4f (1/12=%.4f)"%(y*log(x)/x**2,1/12))
for e in (18,30,60,120,300,450):
    t=2.0**e; b=floor((t/(4*log2(4*t)))**(1/9)); d=ceil(t/log2(b)) if e<50 else t/log2(b)
    k=t*log(2); print("upper t=2^%d b=%g ratio=%.3f (limit 45)"%(e,b,5*t*d*log(2)*log(k)/k**2))
K=2.0**20
for lk in (18,): print("sec4.3 constant 1/(8K^2)+1/16+K^-1/2 at K=2^18:",1/(8*2.0**36)+1/16+2.0**-9)
