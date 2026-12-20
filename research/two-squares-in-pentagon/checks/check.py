"""Independent, standard-library verifier. See proof.md, independent check."""
from fractions import Fraction as Q
from math import isqrt
import json
import sys


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


class I:
    """Closed interval. All endpoint operations use exact rational arithmetic."""
    def __init__(self, lo, hi=None):
        self.l = Q(lo)
        self.h = self.l if hi is None else Q(hi)
        require(self.l <= self.h, "reversed interval")

    @staticmethod
    def cast(x):
        return x if isinstance(x, I) else I(x)

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, x):
        x = I.cast(x)
        return I(self.l + x.l, self.h + x.h)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        x = I.cast(x)
        a = [s*t for s in (self.l, self.h) for t in (x.l, x.h)]
        return I(min(a), max(a))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = I.cast(x)
        require(x.l > 0, "division needs positive divisor")
        return self * I(1/x.h, 1/x.l)

    def __abs__(self):
        if self.h < 0:
            return -self
        if self.l >= 0:
            return self
        return I(0, max(-self.l, self.h))

    def sqrt(self):
        require(self.l >= 0, "negative radicand")
        scale = 10**30

        def down(x):
            return isqrt((scale**2 * x.numerator) // x.denominator)

        return I(Q(down(self.l), scale), Q(down(self.h)+1, scale))


def prove_floor(val, digits, n, label):
    require(type(n) is int and n < val.l*10**digits and
            val.h*10**digits < n+1, "bad floor at "+label)


def check(obj):
    require(set(obj) == {"r_floor_18", "M_floor_14", "gaps_floor_9"}, "wrong fields")
    r = (5 - 2*I(5).sqrt()).sqrt()
    prove_floor(r, 18, obj["r_floor_18"], "r")
    p = (1-r*r)/(2*r)
    K = 2+r
    M = (5+r*r)/(2*r*K)
    prove_floor(M, 14, obj["M_floor_14"], "M")
    require(Q("1.39525645615498") < M.l and M.h < Q("1.39525645615499"), "M")
    require(M.h < Q("1.39526") and M.l > Q("1.395255") and
            (M*Q(7,10)).h < 1, "rounding or multiplier")
    third = I(Q(1,3))
    require(0 < p.l and p.h < third.l and 2*third.h < r.l and r.h < 1, "slopes")
    require((1-p*r).l > 0 and ((1+(1+r*r).sqrt())/(2*r) - K/2).l > 0,
            "base multiplier or roof clearance")

    # On t=z>0, divide the quadratic-root minorant gap by z.
    u = I(0, third.h)
    beta = Q(7,10)
    require((beta-p*r+(2-K/2)*u+beta*u*u/2).l > 0, "A diagonal")
    require((beta+(2-I(1)/r-K/2)*u+beta*u*u/2).l > 0, "B diagonal")

    table = dict(obj["gaps_floor_9"])
    for group in ("A", "B"):
        a = p if group == "A" else r
        positions = {"zero": I(0), "third": third, "left": I(-1),
                     "right": I(1), "negative": -a, "positive": a}
        for tn in ("zero", "third"):
            t = positions[tn]
            for zn, z in positions.items():
                if tn == zn == "zero":  # exact identity, proved in the text
                    continue
                key = "/".join((group, tn, zn))
                # Explicit sums of projections. No numerical angles or LP calls.
                cost = abs(t-z)+abs(1+t*z)
                if group == "A":
                    cost += (1-p*(r-t))*(1+abs(z))
                    cost += r*(abs(1-p*z)+abs(p+z))/2
                    cost += (r-2*t)*(abs(1+p*z)+abs(p-z))/2
                else:
                    cost += (r+t)*(abs(r-z)+abs(1+r*z))/(2*r)
                    cost += (r-t)*(abs(r+z)+abs(1-r*z))/(2*r)
                gap = cost - (K-beta*t)*(1+z*z).sqrt()
                require(gap.l > 0, "nonpositive gap at "+key)
                require(key in table, "missing "+key)
                prove_floor(gap, 9, table.pop(key), key)
    require(not table, "extra table entries")


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate key")
    return result


if __name__ == "__main__":
    with open(sys.argv[1] if len(sys.argv) > 1 else "checks/cert.json") as f:
        check(json.load(f, object_pairs_hook=unique))
    print("OK: radical and value, slopes, rounding, diagonal bounds, all endpoint gaps")
