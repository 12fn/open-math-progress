"""Check the withdrawn coefficients and the numerical evidence for Fig. 1."""
from fractions import Fraction as F
import json
from math import sqrt
from pathlib import Path
from verify import vec, pol, turn, mincheck, pct, bin7, test, E, P, D

A = vec("2.641 .8830 .05313 1.392 .5121 .03944")
A[:3] = [a/2 for a in A[:3]]
test(A[:2]+A[3:] == D[:2]+D[3:] and A[2] == F(".026565"))
h = pol(A)[2]
test(max(h[:2]) < 0 < min(h[2:]))
ab = turn(A, (".625616575265","-.0125895"))
for z, origin, lens, minimum in [
    (1,".0214516",".4305848804","-.0115517"),
    (3,".0087735",".3357224613","-.0074380"),
]:
    bin7(pct(A,z), origin)
    mincheck(A,z,(lens,minimum),ab)
print("PASS 2010 coefficients: both maxima at lens zero, source 1 exceeds 0.02%")

# Table I percentages in hundredths. None means strictly below 0.01%.
table = [[187,138,25,8,6], [26,18,2,1,None], [3,1,None,None,None]]
for coeff, expected in [(A,14),(E,9),(P,2)]:
    count = 0
    for j, row in enumerate(table,2):
        for z, column in zip([F(".03"),F(".1"),1,10,1000],row):
            interval = pct(coeff,z,0,F(j,10))
            test(interval.l*interval.h>0)
            a,b = sorted([abs(100*interval.l),abs(100*interval.h)])
            if column is None:
                test(b<1 or a>1)
                count += b<1
            else:
                test(round(a)==round(b))
                count += round(a)==column
    test(count == expected,count,expected)
print("PASS Table I: 14 of 15 for 2010, 9 for fractions, 2 for printed")

# Illustrative floating-point comparison with the digitized line, not a bound.
def plot_gap(v):
    a,b,c,d,e,f = map(float,v)
    def estimate(s):
        x = (7/3)*s**6
        return s*(1+a*x+b*x*x+c*x**3)/(1+d*x+e*x*x+f*x**3)
    def gap(X,Y):
        z = 10**((X-6840)/1587+2)
        s = 1/sqrt(1+z)
        n = 4096
        step = (1-s)/n
        # Midpoint integration in sqrt(scale factor).
        truth = step*sum((1+(7/3)*(s+(i+.5)*step)**6)**(-.5) for i in range(n))
        return abs(100*abs((estimate(1)-estimate(s))/truth-1)-(Y-768)/13280)
    return max(gap(*pt) for pt in points)

path = Path(__file__).resolve().parents[1]/"audit-opus"/"fig1-this-paper-curve.json"
points = json.loads(path.read_text())
test(len(points)==69)
gaps = list(map(plot_gap,[A,E,P]))
test(gaps[0]<.0002 and gaps[1]>.012 and gaps[2]>.034, gaps)
print("Fig. 1 max gaps (2010, fractions, printed), numerical:", *("%.6f"%x for x in gaps))

# Two redshifts on the wcosmo comparison grid, using the exact integral.
for i, lo, hi in [(13,"-.0024013","-.0698191"), (59,"-.0293014","-.0439443")]:
    z = F(".0001")+(5-F(".0001"))*i/99
    bin7(pct(P,z,0,F(".3")),lo)
    bin7(pct(P,z,0,F(".5")),hi)
print("PASS both reversals on the wcosmo grid")
