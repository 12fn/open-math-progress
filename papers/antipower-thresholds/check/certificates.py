"""Exact certificates for the slopes in Table 1 of the paper. No external packages required."""
from fractions import Fraction
from math import ceil

def cells(r, q):
    # Open cells for 0<x, 0<y, x+r*y<q.
    slopes = sorted({Fraction(a,b) for b in range(1,r+1)
                     for a in range(q*b//r+1)})
    for lo, hi in zip(slopes,slopes[1:]):
        a = lo.numerator + hi.numerator
        b = lo.denominator + hi.denominator
        left = {j*b-i*a for i in range(r+1) for j in range(q+1)
                if 0 <= j*b-i*a < q*b-r*a}
        for x in left:
            t = [(x+i*a)//b for i in range(r+1)]
            low = max(t[i]*lo.denominator+(r-i)*lo.numerator for i in range(r+1))
            clean = [(i,t[i]) for i in range(r) if t[i]==t[i+1]]
            yield Fraction(low,lo.denominator), clean

def first_bad(r,p,phases):
    ans = len(phases)
    for lower,clean in cells(r,len(phases)):
        if lower>=ans or len(clean)>p:
            continue
        for d in range(p):
            if len({(i*d+phases[j])%p for i,j in clean})==len(clean):
                ans=lower
                break
    return ans

rows = [
(6,3,[0,1,1,0]),
(7,4,[0,2,0,2,0]),
(8,4,[0,2,0,2,0,0]),
(9,6,[0,0,2,0,0]),
(10,6,[0,0,0,2,0,3]),
(11,8,[0,0,2,0,2,0,0]),
(12,8,[0,0,2,0,2,0,0,2]),
(13,8,[0,0,0,2,0,2,0,0,4]),
(14,10,[0,1,3,1,3,9,3,0,0]),
(15,12,[0,0,2,0,6,6,0,10,0,0])]

spans=[Fraction(7,2),Fraction(23,5),Fraction(26,5),5,6,7,8,9,Fraction(65,8),10]
if __name__=='__main__':
    print('r p phases span slope')
    for (r,p,a),span in zip(rows,spans,strict=True):
        assert len(a)==ceil(span)<=r-1 and 2<=p<=r-2
        assert first_bad(r,p,a)==span
        print(r,p,a,span,p*span)
