from mpmath import *
import shape
mp.dps=60
for s in ('0.627237841009447','0.627237841009448','0.627237841009447225269776496251'):
    n=mpf(s); a=1/(2*n); print(n, [(e,nstr(shape.moments(n,mpf(10)**e)[1],8)) for e in (-70,-60,-52,-48,-44,-40,-30,-20,-10,-4,0)])
n=mpf('0.627237841009448'); lo,hi=mpf(10)**-70,mpf(1)
for _ in range(60):
    m=sqrt(lo*hi)
    if shape.moments(n,m)[1]>0: lo=m
    else: hi=m
print('max at R=',nstr(sqrt(lo),8))
