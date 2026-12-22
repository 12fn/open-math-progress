"""Verify both certificates with integer counts of equiprobable tickets and normalized wealth."""
import json
from fractions import Fraction as Q
from pathlib import Path
import sys

def require(test, why):
    if not test:
        raise ValueError(why)

def bounds(r, alpha, w, f, depth, initial):
    # Each live outcome string of length k has integer multiplicity out of den**k.
    den, wins = w.denominator, w.numerator
    live = {f: 1}
    hit = broke = 0
    for k in range(depth):
        hit *= den
        broke *= den
        children = {}
        for x, count in live.items():
            require(0 < x < 1, "nonlive parent")
            stake = initial if k == 0 and initial is not None else min(x, (1+alpha-x)/r)
            require(0 <= stake <= x, "illegal bet")
            for change, mult in ((r*stake, wins), (-stake, den-wins)):
                z = (x + change)/(1 + alpha)
                weight = count * mult
                if z >= 1:
                    hit += weight
                elif z == 0:
                    broke += weight
                else:
                    require(z > 0, "negative fortune")
                    children[z] = children.get(z, 0) + weight
        live = children
        require(hit + broke + sum(live.values()) == den**(k+1), "mass balance")
    return Q(hit, den**depth), 1-Q(broke, den**depth)

def verify(rows):
    # Endpoint inequalities used in the uniform-neighborhood proof, k = 2.
    b0, p = Q(4,5), Q(11,20)
    M = p + (1-p)*p**2
    require(2*b0**3 >= 1 and 1/(5*b0) <= Q(1,4) <= b0**2, "large b")
    require(M+p**2 < 1 and p*M < 1-p, "large b at 11/20")
    require(len(rows) == 2, "expected two records")
    for c, expected in zip(rows, [(Q(3,4),Q(1,6),Q(57,100),Q(199,300),Q(1,2)),
                                  (Q(7,10),Q(7,50),Q(587,1000),Q(1234971593784,1885747578125),
                                   Q(1173402364743,3771495156250))]):
        keys = 'r alpha w fortune stake lower7 upper15'.split()
        require(set(c) == set(keys), "record fields")
        r,a,w,f,s,L,U = (Q(c[key]) for key in keys)
        require((r,a,w,f,s) == expected, "wrong instance")
        b = (1+a)/(1+r)
        require(0 < a < r < 1 and Q(1,2) < w < 1/(1+r), "parameters")
        require(0 < s < f < b, "initial bet")
        d = (1-r)/r**2
        require(b < r and w*(2*w-1)*(1+a) > (1-w)**2*d, "outside open region")
        lo = bounds(r,a,w,f,7,s)[0]
        hi = bounds(r,a,w,f,15,None)[1]
        require(lo == L and hi == U, "false probability bound")
        require(lo > hi, "no separation")
        if r == Q(3,4):
            require(((f+r*s)/(1+a),(f-s)/(1+a)) == (Q(89,100),Q(7,50)), "children")
            require(lo == Q('0.430405748451') and hi < Q('0.429708'), "reported bounds")
        else:
            require(lo-hi > Q('0.00229'), "reported margin")
        print(f"r={r} lower={lo} upper={hi} gap at least {lo-hi}")

if __name__ == "__main__":
    verify(json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'certificates.json').read_text()))
