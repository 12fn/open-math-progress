"""Exact checks on the numerical margins of §§10, 19–22."""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter


def need(condition, message):
    if not condition:
        raise ValueError(message)


def bounds(exponent, root, shift):
    # Compute the two bases again from the generating functions.
    z = F(41, 50)
    base = z*(2-z)/(1-z)
    need(base == F(2419, 450) and base**1000 < 2**2427
         and z**1000 * 2**287 > 1, 'rank enumeration')
    # At both ends of each linear piece, and at the infinite end by slope.
    A, B, C = F(1826, 1000), F(413, 1000), F(299, 1000)
    cut = F(24, 5)
    for x in (0, 1, cut):
        need(abs(x-1) <= A+B*x, 'sum range')
    need(2427+287*cut <= 1000*(A+B*cut) and 287 < 1000*B, 'long increments')
    z = F(23, 100)
    need((1+z)**1000 < 2**299 and (z*(1+z))**1000 * 2**1826 > 1,
         'binary weight')
    need(A == 1+2*B and A-1+C >= 1, 'truncation')
    need(B+(1-B+C)*(1-exponent) < exponent and 3*(1-exponent) < 1,
         'density exponent')
    low = F(55999, 10000)
    need(F(35715, 100000) < F(49, 768)*(low-F(1, 2048)), 'orbit')
    gap = F(11958, 100000)
    need(min(F(1, 28*4), F(41, 672*8))*F(14, 5)*low > gap
         and gap*2**23 > root**2, 'square root')
    need(gap*2**42 > 525000000000 and gap*2**53 > 2**49
         and 2**66 > 10000*2**49, 'upper strips')
    z = F(4, 5)
    V = z*(2-z)/(1-z)
    ratio = 2*V*z**2
    need((2+z/(1-z))/(V-2) < 3 and V/(V-2) < 2
         and 1/(2*z-1)+1/(1-z) < 7, 'record factors')
    need(630/(ratio-1) < 124 and 124*z**31 < F(1, 4), 'record sum')
    need(ratio**5 < 2**shift * z**(5+shift), 'interval exponent')
    z = F(8, 9)
    r = 48
    need(87*F(5, 4)*2**14*z**29*11/(20*z*z-1) < 2**16
         and 2**16*(20/z**7/64)**r < F(1, 8), 'short run')
    need(27*r*r*(114*r)**4*16*8 < 2**(r+29)
         and (r+1)**6 < 2*r**6, 'long run')


def run():
    args = F(689, 1000), 1001, 22
    bounds(*args)
    for pos, value, message in [(0,F(688,1000),'density exponent'),
                                (1,1002,'square root'),
                                (2,21,'interval exponent')]:
        bad = list(args)
        bad[pos] = value
        try:
            bounds(*bad)
        except ValueError as exc:
            if str(exc) != message:
                raise
            print('Rejected mutation of', exc)
        else:
            raise RuntimeError('accepted altered bound')
    # Check reported table sizes separately from the mathematical tests.
    for filename, sizes in (('affine.txt',{0:686,20:469,21:8,22:1}),
                            ('affine12.txt',{0:920,20:539,21:7,22:1,5446:2})):
        rows = Path(filename).read_text().splitlines()
        need(Counter(int(r.split()[0]) for r in rows) == sizes, filename)
    print('Verified numerical margins and affine row counts')


if __name__ == '__main__':
    run()
