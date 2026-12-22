"""Exact bounds from alternating tails. Integer arguments 1 to 50."""
from fractions import Fraction as F
from math import factorial

for t,sample in [(1,986),(3,896),(5,778),(11,523),(50,179)]:
    H = num = den = F(0)
    for k in range(221):
        H += F(1,k+1)
        den += F((-t)**k,factorial(k+1))
        num += F(2*(-t)**k,factorial(k+2))*H
        if k == 219:
            nlo,dlo = num,den
    assert min(nlo,dlo)>0
    lower,upper = nlo/den,num/dlo
    assert F(2*sample-1,2000)<lower<=upper<F(2*sample+1,2000)
    print(t,'C strictly between',int(lower*10**15),'and',int(upper*10**15)+1,'times 10^-15')
