#!/usr/bin/env python3
"""Exact check of the four examples, from the closed form of the outage. Standard library only."""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def poly(t, degree):
    # Horner evaluation of the Taylor polynomial for exp(-t).
    v = Q(1)
    for k in range(degree, 0, -1):
        v = 1 - v * t / k
    return v


def enclose(t):
    require(type(t) is Q and t > 0, "invalid exponent")
    if t >= 40:
        # exp(1) > 2, so 0 < exp(-t) < 2^(-n) for the whole number n below t.
        return Q(0), Q(1, 2**int(t))
    return poly(t, 89), poly(t, 90)


def verify(case, spec):
    name, gain, direct, relay, threshold, scale, shares = spec
    require(type(case) is dict and set(case) ==
            {"name", "sr", "direct", "relay", "threshold", "scale", "rows"}, "keys")
    params = tuple(case[k] for k in ("name", "sr", "direct", "relay", "threshold", "scale"))
    require(all(type(x) is type(y) and x == y for x, y in zip(params, spec)), "parameters")
    rows = case["rows"]
    require(type(rows) is list and len(rows) == 3, "row count")
    bounds = []
    for row, share in zip(rows, shares):
        require(type(row) is list and len(row) == 3 and row[0] == share, "share")
        _, lo, hi = row
        require(type(lo) is type(hi) is int and 0 <= lo < hi <= scale and hi == lo + 1,
                "interval format")
        q = Q(share)
        u = 1 - q
        # In all cases P_t = N_r = N_d = a = b = 1.
        s = gain*q/(1+u)
        ld, lr = 1/(direct*q), 1/(Q(relay)*u)
        c = ld*(threshold-s)/(1+s)
        require(0 < q < 1 and c < 0 and lr+c != 0, "wrong branch")
        # Bound the two terms of the outage directly, with signed coefficients.
        lower = upper = Q(1)
        for coefficient, t in ((-lr/(lr+c), ld*threshold),
                               (-c/(lr+c), lr*(1+s)*threshold/(s-threshold))):
            left, right = enclose(t)
            require(left < right, "exponential bounds")
            if coefficient < 0:
                left, right = right, left
            lower += coefficient*left
            upper += coefficient*right
        require(lo < scale*lower < scale*upper < hi, f"{name} {share} containment")
        bounds.append((q, lo, hi))
        print(f"{name} q={q}: {lo} < {scale} * outage < {hi}")
    first, middle, last = bounds
    require(first[0] < middle[0] < last[0], "ordering")
    gap = middle[1] - max(first[2], last[2])
    require(gap > 0, "separation")
    if name.startswith("low"):
        require(all(100*b[2] < scale for b in bounds), "one percent")
    print(f"  so the middle outage exceeds both outer ones by more than {gap}/{scale}")


# The parameters are fixed here, so a certificate cannot change the claim.
SPECS = [
    ("equal gains", 10000, 1, "1", 2, 10**6, ("1/5", "1/2", "19/20")),
    ("unequal gains", 100, 1, "2", 5, 10**6, ("3/10", "7/10", "9/10")),
    ("low outage A", 1000, 100, "100199/100000", 1, 10**12,
     ("19/20", "99/100", "999/1000")),
    ("low outage B", 10000, 100, "19991999/19998000", 1, 10**12,
     ("449/500", "237/250", "99999/100000")),
]


def check(data):
    require(type(data) is list and len(data) == len(SPECS), "case count")
    for case, spec in zip(data, SPECS):
        verify(case, spec)


if __name__ == "__main__":
    try:
        path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificates.json")
        check(json.loads(path.read_text()))
    except (ValueError, TypeError, OSError) as exc:
        sys.exit(f"REJECT: {exc}")
    print("PASS")
