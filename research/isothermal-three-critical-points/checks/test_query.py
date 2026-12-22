"""Compare the direct classifier against independent radial Sturm counts."""
from fractions import Fraction as Q
from classify import classify
from check import exterior, radial, require

for k in [1,2]:
    for s in [Q(1,250),Q(1,50*k),Q(1,25),Q(1,20),Q(1,3)]:
        for L in [10,Q(324,25),14,18]:
            count,excess=exterior(radial(k,s,L))
            require(excess==0 and classify(k,s,L)==(1,)*count,'rational query')
print('Query comparisons passed')
