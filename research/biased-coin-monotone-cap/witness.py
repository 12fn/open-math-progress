"""Exact independent path sum, in units of 1/20 per step."""
from itertools import product
from fractions import Fraction
n=12
total=moment=0
for path in product([-1,1],repeat=n):
    s=score=0
    mass=1
    for i,t in enumerate(path):
        mass*=10 if s%2==0 else 19 if t*s<0 else 1
        s+=t
        score+=(-1)**i*t
    total+=mass
    moment+=mass*score**2
assert total==20**n and moment==93499901760000000
assert Fraction(moment,total*n)==Fraction(97395731,51200000)
print(moment,total,Fraction(moment,total*n))
assert 10*moment>19*total*n
