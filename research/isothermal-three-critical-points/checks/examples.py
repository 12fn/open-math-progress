"""Rational brackets for the examples and the numerical comparisons."""
from fractions import Fraction as F
from check import require, radial, val, disc4, exterior

def sign(k, s, lam):
    d = disc4(radial(k,F(s),F(lam)**2))
    return (d>0)-(d<0)

for k, lam, s, roots, ends, crossing in [
    (1,'3.37','.0333',[7778,9517,12257],[33139,33456],1963827),
    (2,'3.385','.01725',[8088,9594,11332],[17207,17280],1004664)
]:
    poly = radial(k,F(s),F(lam)**2)
    displayed = {
        1: '0.0333 -1.0333 10.97871523 -44.29304569 44.67123046',
        2: '0.0345 -1.05175 11.0629162375 -44.44931933125 44.6469737125'
    }
    require(poly[::-1]==list(map(F,displayed[k].split())),'solver coefficients')
    require(exterior(poly)==(3,0),'exterior count')
    for n in roots:
        require(val(poly,F(2*n-1,2000))*val(poly,F(2*n+1,2000))<0,'root bracket')
    for n,h,direction in [(ends[0],10**6,1),(ends[1],10**6,-1),(crossing,10**8,-1)]:
        angle = '4' if h==10**8 else lam
        for delta in (-1,1):
            require(sign(k,F(2*n+delta,2*h),angle)==delta*direction,'fold bracket')
    print('k =',k,'three radius brackets, two sound endpoints and lambda = 4 verified')

# Increasing s moves each fold to smaller lambda. The signs locate both
# folds at each end of a conservative enclosure for the printed OB slice.
for k,s0,s1,lower,upper in [
    (1,'.025719','.025938',['3.457','3.460'],['3.625','3.635']),
    (2,'.012835','.012946',['3.4798','3.4821'],['3.665','3.675'])
]:
    for s,expected in [(s0,[-1,1,1,1]),(s1,[-1,1,-1,-1])]:
        require([sign(k,s,x) for x in lower+upper]==expected,'printed interval')
print('Both conditional left-edge enclosures verified')
