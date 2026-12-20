"""Construct the rational certificate by Gaussian moment expansion and the lower bound.
Run from the project root. All arrays contain ascending powers of t.
"""
import json
from fractions import Fraction as Q
from math import factorial as fac


def derive():
    moments = [Q(1), Q(1, 2)]
    for j in range(1, 9):
        moments.append((moments[-1] + j * moments[-2]) / 2)
    m = moments
    a = m[3] / 3
    b = m[6] / 18 - m[4] / 4
    c = m[5] / 5 - m[7] / 12 + m[9] / 162
    logI = [a, b - a*a/2, c - a*b + a**3/3]

    # Coefficients of t^2 k, t^2 k^2, t^3 k, t^3 k^2 in log g.
    # The -k log r cancels the term from differentiating sqrt(n).
    weights = [Q(0), Q(1,4), a/2, -Q(1,8)]
    u, v, w, x = weights
    # N p = 1-t+O(t^2), N(N-1) p^2 = 1-2t+O(t^2).
    lower = [0, 0, 2*(u+2*v), 2*(w+2*x-u-3*v)]
    # t^(-2) log(1 + t^2 exp(-t))
    odds = [Q((-1)**j, fac(j)) -
            (Q((-2)**(j-2), 2*fac(j-2)) if j >= 2 else 0)
            for j in range(4)]
    # Omit -log 2, represented separately from the rationals.
    scaled = [2*i+j+k for i,j,k in zip([-Q(1,4)]+logI, odds, lower)]
    # The paper's stage-one expression uses r0=r*g(1).
    change = 2*(u+v)
    stage_one = [scaled[2] - lower[2] + change]
    split = [stage_one[0]-Q(17,48), scaled[2]-stage_one[0]]
    return dict(stage_one=stage_one,split=split,moments=m, integral=[a,b,c], logI=logI, weights=weights,
                lower=lower, odds=odds, scaled=scaled,
                residual=[scaled[2]-Q(17,48)])

if __name__ == '__main__':
    print(json.dumps({k:list(map(str,v)) for k,v in derive().items()},indent=2))
