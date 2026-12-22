"""Dyadic interval implementation of proof.md (one folder up), Sections 1 and 9.

For fixed m the theorem applies eventually. This program proves separation
on the generated list. It does not evaluate the threshold in Section 7.
Use python3 -B candidates.py m n [bits].
"""
import sys
from math import isqrt

S = 1 << 192


class Interval:
    """Endpoints lo/S, hi/S, outward rounding. S is fixed per run."""
    def __init__(self, lo, hi):
        if hi < lo:
            raise ArithmeticError("empty interval")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, y):
        y = iv(y)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return y + (-self)

    def __mul__(self, y):
        y = iv(y)
        a, b, c, d = self.lo, self.hi, y.lo, y.hi
        w = (a*c, a*d, b*c, b*d)
        return Interval(min(w)//S, -(-max(w)//S))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = iv(y)
        if y.lo <= 0:
            raise ArithmeticError("division needs a positive denominator")
        return Interval((self.lo*S)//(y.hi if self.lo >= 0 else y.lo),
                        -((-self.hi*S)//(y.lo if self.hi >= 0 else y.hi)))

    def __rtruediv__(self, y):
        return iv(y) / self

    def sqrt(self):
        a, b = isqrt(self.lo*S), isqrt(self.hi*S)
        return Interval(a, b + int(b*b < self.hi*S))

    def bounds(self, places=12):
        def fmt(x):
            t, r = divmod(abs(x), 10**places)
            return ("-" if x < 0 else "") + str(t) + "." + str(r).zfill(places)
        return "[" + fmt(self.lo*10**places//S) + ", " + fmt(-(-self.hi*10**places//S)) + "]"


def iv(x):
    if isinstance(x, Interval):
        return x
    if type(x) is not int:
        raise TypeError(x)
    return Interval(x*S, x*S)


def center(m, n):
    q = m-1
    lo, hi = 0, m*S
    while hi-lo > 1:
        h = (lo+hi)//2
        if 2*h*h*(S+h) < m*S**3:
            lo = h
        else:
            hi = h
    k = Interval(lo, hi)
    a = 2 + k/(1+k)
    gamma = [iv(0) for _ in range(q+2)]
    gamma[1] = -1-3*k+1/(1+k)
    if q >= 2:
        gamma[1] -= k
        gamma[2] = -k
    cost = 2*m*n*(iv(n)/m).sqrt()

    def evaluate(left, right):
        v = [None, Interval(left, right)]
        term = iv(2*n)
        for i in range(1, q+1):
            if v[i].hi <= 0:
                return -1, None
            if v[i].lo <= 0:
                return 0, None
            term = term/v[i]
            w = v[i]+gamma[i]-gamma[i+1]-term
            if i == 1:
                w -= cost/(v[i]*v[i])
            v.append(w)
        return (1 if v[-1].lo > 0 else -1 if v[-1].hi < 0 else 0), v[1:-1]

    lo, hi = 0, (n+m+2)*S
    while True:
        sign, _ = evaluate(hi, hi)
        if sign > 0:
            break
        hi *= 2
        if hi > S*(n+m+2)**4:
            raise ArithmeticError("increase bits for bracket")
    while hi-lo > 3:
        if hi-lo < S:
            _, v = evaluate(lo, hi)
            if v and all(128*m*(x.hi-x.lo) < S for x in v):
                return v, a
        for h in ((lo+hi)//2, (2*lo+hi)//3, (lo+2*hi)//3):
            sign, _ = evaluate(h, h)
            if sign < 0:
                lo = h
                break
            if sign > 0:
                hi = h
                break
        else:
            break
    raise ArithmeticError("increase bits for center")


def candidates(m, n, v, a):
    def visit(i, suffix, deviation):
        step = 1 if i else m
        offset = 0 if i else (-n-m+1-sum(suffix)) % m
        centre = v[i] - deviation/(2 if i else a)
        if (centre.hi-centre.lo)*16 > S:
            raise ArithmeticError("increase bits for rounding")
        # Use the midpoint of this certified enclosure as rounding center.
        diff = centre.lo + centre.hi - 2*S*offset
        b, r = divmod(diff, 2*S*step)
        for j in range(b, b+1+int(r != 0)):
            x = offset+j*step
            if i:
                yield from visit(i-1, (x,)+suffix, deviation+x-v[i])
            else:
                yield (x,)+suffix
    yield from visit(m-2, (), iv(0))


def degree_tuple(m, n, s):
    d, rem = divmod(n+m-1+sum(s), m)
    if rem:
        raise ArithmeticError("invalid residue")
    return (d,)+tuple(d-x for x in s)


def path_score(m, n, s):
    d = degree_tuple(m, n, s)
    if min(d) < 2 or min(s) < 3:
        raise ArithmeticError("outside implementation range (need degrees >=2, gaps >=3)")
    # At trial delta=h/S the backward ratios are positive, <=1.
    # The last computed ratio decreases with delta.
    lo, hi = 0, S
    while hi-lo > 1:
        h = (lo+hi)//2
        num, den = 0, 1
        for x in reversed(s):
            num, den = S*den, (S*x+h)*den-S*num
        if h*den < S*num:
            lo = h
        else:
            hi = h
    delta = Interval(lo, hi)
    ratios = [iv(0)]
    for x in reversed(s):
        ratios.append(1/(x+delta-ratios[-1]))
    t = [iv(1)]
    for r in ratios[:0:-1]:
        t.append(t[-1]*r)
    lam = (d[0]+delta).sqrt()
    score = (m+n-sum((1+di/lam)*ti for di, ti in zip(d, t)))
    return score / sum(x*x for x in t).sqrt()


def run(m, n, bits):
    global S
    if m < 2 or n < 1 or bits < 32:
        raise ValueError("need m>=2, n>=1, bits>=32")
    S = 1 << bits
    v, a = center(m, n)
    scores = [(path_score(m, n, s), s) for s in candidates(m, n, v, a)]
    scores.sort(key=lambda item: item[0].lo, reverse=True)
    best, gaps = scores[0]
    print("m", m, "n", n, "bits", bits, "candidates", len(scores))
    print("center", *(x.bounds(4) for x in v))
    if len(scores) > 1:
        margin = best.lo-max(x.hi for x, _ in scores[1:])
        if margin <= 0:
            raise ArithmeticError("unresolved scores, increase bits or test equality")
        print("certified margin at least 2^", margin.bit_length()-1-bits, sep="")
    print("winning gaps on list", *gaps)
    print("degrees", *degree_tuple(m, n, gaps))
    print("D", best.bounds())
    print("N-1-R-D", (m+n-1-(iv(n)/m).sqrt()-best).bounds())


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv)>3 else 192)

