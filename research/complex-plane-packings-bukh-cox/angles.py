"""Verify all decimal brackets by rational arithmetic, independent of the lifts."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

def require(test,label):
    if not test:
        raise ValueError(label)

def cos_bound(x,degree):
    require(0 < x < 2, "cosine range")
    return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(degree+1))

def check(path):
    lo = Q("1.73205080756887729352")
    hi = lo+Q(1,10**20)
    require(lo**2<3<hi**2, "sqrt")
    pl = Q("3.14159265358979323846")
    pu = pl+Q(1,10**20)
    require(cos_bound(pl/2,17)>0>cos_bound(pu/2,16), "pi")
    rows = Path(path).read_text().splitlines()
    require(len(rows)==2, "row count")
    u = Q(1,10**12)
    for r,row in enumerate(rows,2):
        index,m,a,f = map(Q,row.split())
        require(index==r,"index")
        ml,mh = 1/(r*(1+hi)-1),1/(r*(1+lo)-1)
        require(0<m<ml<mh<m+u<1,"coherence")
        for left,right in [(a,a+u),(f*pu/2,(f+u)*pl/2)]:
            require(cos_bound(left,17)>mh and cos_bound(right,16)<ml,"angle")
        require(f > (Q('0.8559') if r==2 else Q('0.9027')), "scaled comparison")
        if r==2:
            require(a > Q('1.3444'),"radian comparison")
    print("angles OK: endpoints in intervals.txt are lower bounds with width 10^-12")

if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else 'intervals.txt')
