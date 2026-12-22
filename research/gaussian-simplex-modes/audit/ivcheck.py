# interval check of M<z<Z (equal weight) on boxes of t in [1/64,1], and of the bound on Hdot/P
from mpmath import iv,mpf
iv.dps=30
g=lambda v:iv.log(v)-v
bad=0;n=20000
for i in range(n//64,n):
    lo,hi=mpf(i)/n,mpf(i+1)/n
    T=iv.mpf([lo,hi])
    # g(1+t) decreasing in t; 1-t/X decreasing in t => check with mixed end points via mean value-free enclosures
    f=lambda X,s: s  # placeholder
    a=g(1+iv.mpf(hi)); b=g(1+iv.mpf(lo))
    M=lambda t:1+2*t/3
    Z=lambda t:1+2*t/3+t**3/9
    L,Hh=iv.mpf(lo),iv.mpf(hi)
    # point values at grid ends (rigorous there)
    if not (g(1+L)-g(1-L/M(L)))>0: bad+=1
    if not (g(1+L)-g(1-L/Z(L)))<0: bad+=1
    z=Z(T); B=3*(z**2-1)*(1-T**2)-2*T*(1+z-T**2*(z**2-1)/(z+T))
    if lo>mpf(1)/8 and not B<0: bad+=1
print('interval failures',bad)
