"""Exact rational enclosure of a negative radial derivative at n = 9 (a remark in the paper, not part of the proof)."""
from fractions import Fraction as Q
from math import factorial
from constants import check,lo,hi

def times(a,b):
    products=[x*y for x in a for y in b]
    return min(products),max(products)

def trig(x,j):
    # Degree 30, with |31st derivative| <= 1
    v=sum((-1)**(i//2)*x**i/factorial(i) for i in range(j,31,2))
    r=x**31/factorial(31)
    return v-r,v+r

angles=[Q(i,1000) for i in (-2036,-1453,-943,-465,0,465,943,1453,2036)]
a=b=0
for j,y in enumerate(angles):
    for i,x in enumerate(angles[:j]):
        t=y-x
        s,S=trig(t/2,1)
        check(s>0)
        c=trig(t/2,0)
        h,H=times(c,(1/(4*S*S),1/(4*s*s)))
        u,v=trig(t,1)
        l,r=times((u-H,v-h),(t-2*(j-i)*hi/9,t-2*(j-i)*lo/9))
        a+=l
        b+=r
check(Q(-33,100)<a<=b<Q(-30,100))
print("PASS -0.33 < radial derivative < -0.30 at the specified nonagon")
