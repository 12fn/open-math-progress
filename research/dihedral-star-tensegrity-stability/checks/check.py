"""Verify the table by root isolation and exact determinant signs. No dependencies."""
from fractions import Fraction as F
from math import comb, gcd
from pathlib import Path
import json
import sys


def require(test, reason):
    if not test:
        raise ValueError(reason)


def unique(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate key")
    return result


def roots(n, hints):
    # Isolate all d roots in (0,1) of sin(nθ)/(sin θ cos^(n even) θ).
    d = (n-1)//2
    def polynomial(u):
        return sum((-1)**j * comb(n,2*j+1) * u**j * (1-u)**(d-j)
                   for j in range(d+1))
    require(type(hints) is list and len(hints) == d, "root count")
    intervals = {}
    last = 0
    for j,m in enumerate(hints,1):
        require(type(m) is int, "root format")
        lo,hi = F(m-1,10**12), F(m+1,10**12)
        require(last < lo < hi < 1, "unordered root bounds")
        require(polynomial(lo)*polynomial(hi) < 0, "missing sign change")
        intervals[j] = lo,hi
        last = hi
    if n%2 == 0:
        intervals[n//2] = F(1),F(1)
    return intervals


def determinant(height, angle, peak):
    # det times h^4/4, directly from the diagonal and off-diagonal norms.
    # Each factor is nonnegative over these intervals.
    a,A = angle
    b,B = peak
    t = height**2
    lo = a*(t+1-A)**2 - A*(1-b)*t**2 - B*(1-a)**2
    hi = A*(t+1-a)**2 - a*(1-B)*t**2 - b*(1-A)**2
    return lo,hi


def verify(data):
    require(type(data) is dict and set(data) == set(map(str,range(3,11))), "sizes")
    lines = []
    for n in range(3,11):
        row = data[str(n)]
        require(type(row) is list and len(row) == 2, "row")
        angles = roots(n,row[0])
        limits = row[1]
        admissible = [v for v in range(1,n//2+1) if gcd(n,v) == 1]
        require(type(limits) is dict and set(limits) == set(map(str,admissible)), "pairs")
        for v in admissible:
            m = limits[str(v)]
            require(type(m) is int and m >= 0, "threshold format")
            if v == n//2:
                require(m == 0, "all-height entry")
                line = "h* = 0"
            else:
                low, high = F(m,10**6), F(m+1,10**6)
                args = angles[v],angles[n//2]
                require(determinant(low,*args)[1] < 0, "lower bound")
                require(determinant(high,*args)[0] > 0, "upper bound")
                def dec(i):
                    return f"{i//10**6}.{i%10**6:06d}"
                line = f"{dec(m)} < h* < {dec(m+1)}"
            lines.append(f"({n},{v})  {line}")
    return lines


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("bounds.json")
    try:
        print(*verify(json.loads(path.read_text(), object_pairs_hook=unique)), sep="\n")
    except ValueError as err:
        sys.exit(f"REJECTED {err}")
