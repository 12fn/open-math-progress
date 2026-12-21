"""Untrusted Decimal search for certificates checked by certify.py."""
from decimal import Decimal as D, localcontext
import json
import sys

from certify import verify


def poly(coeff, t):
    y = D(0)
    for i in range(len(coeff)-1, -1, -1):
        y = coeff[i] + t*y/(i+1)
    return y


def solve(k, C, tol, seeds=()):
    deadlines = []
    d = list(range(k, 0, -1))
    h = list(range(k+1, 1, -1))
    dh = [1]*(k-1)+[2]
    prev = []
    for m in range(1, k):
        hi = deadlines[-1] if deadlines else D(2*k+4)
        lo = D(0)
        target = m*C
        if (prev[0] if prev else D(0)) + k+1 <= target:
            t = lo
        else:
            t = seeds[m-1] if seeds else (hi-1 if deadlines else D(k))
            for _ in range(200):
                e = t.exp()
                P = poly(prev, t)
                score = P*e + poly(h, t)/e - target
                slope = (P+poly(prev[1:], t))*e - poly(dh, t)/e
                if abs(score) < tol:
                    break
                if score > 0:
                    lo = t
                else:
                    hi = t
                u = t-score/slope if slope < 0 else hi
                t = u if lo < u < hi else (lo+hi)/2
            else:
                raise ArithmeticError(("deadline", m))
        deadlines.append(t)
        z = (-t).exp()
        constant = z*(target - z*poly(d, t)) + poly([0]+prev, t)
        prev = [constant]+[-x for x in prev]
    return k+1-k*C+prev[0], deadlines


def candidate(k, digits):
    tol = D(10)**(-digits-15)
    a, b = D(1), D(2)
    fa, _ = solve(k, a, tol)
    fb, _ = solve(k, b, tol)
    for _ in range(150):
        c = b-fb*(b-a)/(fb-fa)
        fc, _ = solve(k, c, tol)
        if abs(fc) < tol*100:
            return int(D(10)**digits/c)
        a, fa, b, fb = b, fb, c, fc
    raise ArithmeticError("ratio")


def propose(k, digits):
    gap = k//2+7
    precision = digits+24+k*gap
    with localcontext() as ctx:
        ctx.prec = digits+30+k*2
        a = candidate(k, digits)

    def side(b):
        with localcontext() as ctx:
            ctx.prec = digits+30+k*2
            _, guess = solve(k, D(10)**digits/b, D(10)**(-digits-10))
            ctx.prec = precision+20+2*k
            _, deadlines = solve(k, D(10)**digits/b, D(10)**(-precision), guess)
            Q = 10**precision
            out = []
            for i, t in enumerate(deadlines):
                z = int(t*Q)
                radius = 10**(14+(i+1)*gap)
                out.append([z-radius, z+radius])
            return out
    record = [k, digits, a, precision, side(a), side(a+1)]
    print(verify(record), flush=True)
    return record


if __name__ == '__main__':
    digits = int(sys.argv[1])
    data = [propose(int(k), digits) for k in sys.argv[2:]]
    with open("proposed.json", "w") as file:
        json.dump(data, file, separators=(',', ':'))
        file.write('\n')
