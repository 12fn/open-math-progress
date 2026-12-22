"""Ball-arithmetic proof of the inequalities written by search.cpp.

    python3 -B leafballs.py FILE:CUTOFF ...      (needs python-flint)

A line of FILE is y5 y7 r b c b c ... in units of 1e-9. Here y5 and y7 are the
multipliers of the edges of degree five and seven, r is the number of incidences
of the edge of degree seven that are not in the partial table yet, and (0,b,c)
are the sorted weights of one tetrahedron. Tetrahedra with equal weights cost
nothing and are left out. The line stands for the inequality

    (y5-y7) pi/3 - sum K(0,b,c) - r max_h K(y7 h)/|h| > CUTOFF,

where h runs over the triples with entries 0, 1, 2 other than (0,0,0), and

    K(w) = sup over angles t of  volume(t) - v3 + sum w_i (t_i - pi/3).

If exp(w_i) are the sides of a triangle, the supremum is at the angles of that
triangle. If one side is longer than the other two together, the function has no
critical point inside, and the supremum is at the flat triple (pi,0,0).
Any undecided comparison stops the program.
"""
import sys
from functools import lru_cache
from itertools import product
from flint import arb, acb, fmpq, ctx

ctx.prec = 120
PI = arb.pi()
R = PI/3
UNIT = 10**9
def lob(t):                     # Lobachevsky function
    return acb(t.cos()**2-t.sin()**2, 2*t.sin()*t.cos()).polylog(2).imag/2
V3 = 3*lob(R)

@lru_cache(None)
def K(b, c):
    assert 0 <= b <= c
    if c == 0:
        return arb(0)
    w = [arb(fmpq(x, UNIT)) for x in (0, b, c)]
    s = [x.exp() for x in w]
    if s[0]+s[1] < s[2]:
        return w[2]*PI-R*(w[1]+w[2])-V3
    assert s[0]+s[1] > s[2], 'undecided triangle'
    v = -V3
    for i in range(3):
        d, e = s[i-1], s[i-2]
        t = ((d*d+e*e-s[i]*s[i])/(2*d*e)).acos()
        v += lob(t)+w[i]*(t-R)
    return v
def cost(w):
    w = sorted(w)
    return K(w[1]-w[0], w[2]-w[0])
@lru_cache(None)
def outside(y):
    return [cost([y*i for i in h])/sum(h) for h in product(range(3), repeat=3) if any(h)]

def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    for spec in sys.argv[1:]:
        name, cutoff = spec.rsplit(':', 1)
        limit, count, least = arb(cutoff), 0, None
        for line in open(name):
            y5, y7, r, *rest = map(int, line.split())
            assert 0 <= r <= 7 and len(rest)%2 == 0
            v = arb(fmpq(y5-y7, UNIT))*R
            for b, c in zip(rest[::2], rest[1::2]):
                v -= K(b, c)
            values = [v-r*o for o in outside(y7)] if r else [v]
            for x in values:
                assert x > limit, line
                least = x if least is None else least.min(x)
            count += 1
        assert count
        print(name, 'all', count, 'inequalities strictly above', cutoff, 'least', least.str(12), flush=True)
if __name__ == '__main__':
    main()
