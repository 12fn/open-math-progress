#!/usr/bin/env python3
"""Exact verification from an eight-cell table. No search, numerical fitting, or floating point."""
from fractions import Fraction
import json
from pathlib import Path
import sys


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unique_keys(items):
    obj = dict(items)
    require(len(obj) == len(items), "duplicate JSON key")
    return obj


def ln_bounds(x):
    # ln x = 2 atanh((x-1)/(x+1)). Bound the remaining geometric tail.
    require(1 < x <= 2, "log argument")
    z = (x-1)/(x+1)
    lo = 2*sum(z**k / k for k in range(1, 25, 2))
    return lo, lo + 2*z**25 / (25*(1-z*z))


def rounded_bits(power, n):
    lo, hi = ln_bounds(power)
    d, e = ln_bounds(Fraction(2))
    scale = 10**8
    k = (scale*lo/(n*e) + Fraction(1,2)) // 1
    require(2*k-1 < 2*scale*lo/(n*e) and 2*scale*hi/(n*d) < 2*k+1, "rounding")
    return f"{k//scale}.{k%scale:08d}"


def table7(counts):
    # Ince's published example, converted from ABS to SAB. Here A=S.
    require(counts == [4, 1, 0, 0, 0, 0, 0, 5], "Table 7 input")
    total = sum(counts)
    pos = common = neg = common_neg = joint_neg = Fraction(1)
    for i, weight in enumerate(counts):
        if not weight:
            continue
        s, a, b = i//4, (i//2)%2, i%2
        require(s == a, "deterministic target")
        ms = sum(counts[4*s:4*s+4])
        mb = sum(counts[b::2])
        msb = counts[4*s+b] + counts[4*s+b+2]
        single = Fraction(msb*total, ms*mb)
        joint = first = Fraction(total, ms)
        coinf = first*single/joint
        if single > 1:
            pos *= single**weight
        elif single < 1:
            neg /= single**weight
        if joint < 1:
            joint_neg /= joint**weight
        if min(single, joint, first, coinf) > 1:
            common *= coinf**weight
        if max(single, joint, first, coinf) < 1:
            common_neg /= coinf**weight
    require(common == pos and common_neg == joint_neg == 1 and neg == 3, "Table 7 edges")
    return dict(counts=counts, singleNegativePower=str(neg),
                jointNegativePower=str(joint_neg), positiveEqualityPower=str(pos))


def check(cert):
    w = cert["counts"]
    require(type(w) is list and len(w) == 8 and
            all(type(t) is int and t > 0 for t in w), "full support")
    n = sum(w)
    require(n == 20, "sample size")
    u, v, x, y, z, r, t, h = w
    even = u*y*r*t
    odd = v*x*z*h
    require(even == odd, "three-factor interaction")
    require(w == [1, 2, 4, 2, 3, 4, 3, 1], "specified example")
    # Direct 2x2 marginal tables, row-major order.
    sa = [u+v, x+y, z+r, t+h]
    sb = [u+x, v+y, z+t, r+h]
    ab = [u+z, v+r, x+t, y+h]
    s = [sa[0]+sa[1], sa[2]+sa[3]]
    a = [ab[0]+ab[1], ab[2]+ab[3]]
    b = [ab[0]+ab[2], ab[1]+ab[3]]
    rows = []
    for i, count in enumerate(w):
        k, l, m = i >> 2, (i >> 1) & 1, i & 1
        e, f, g = sa[2*k+l], sb[2*k+m], ab[2*l+m]
        # Co-information via its alternating joint-entropy formula.
        row = (Fraction(n*e, s[k]*a[l]), Fraction(n*f, s[k]*b[m]),
               Fraction(n*count, s[k]*g), Fraction(n*e*f*g, s[k]*a[l]*b[m]*count))
        require(all(v != 1 for v in row), "tie in sign tests")
        rows.append(row)
    require(all(1 < rows[i][1] < rows[i][3] < rows[i][0] for i in (2, 5)),
            "local positive comparison")
    expected = dict(order="SAB", counts=w, total=n, parity=[even, odd],
                    ratios=[list(map(str, row)) for row in rows])
    signed = Fraction(1)
    for name, direction in (("positive", 1), ("misinformation", -1)):
        cells, pairs = [], []
        shared = single = Fraction(1)
        for i, row in enumerate(rows):
            if all(direction*(v-1) > 0 for v in row):
                cells.append(format(i, "03b"))
                shared *= row[3] ** (direction*w[i])
        # Compute the comparator independently on four SB events.
        for i, count in enumerate(sb):
            likelihood = Fraction(n*count, s[i//2]*b[i%2])
            if direction*(likelihood-1) > 0:
                pairs.append(format(i, "02b"))
                single *= likelihood ** (direction*count)
        require(shared > single > 1, name + " strict violation")
        signed *= (shared/single)**direction
        expected[name] = dict(overlap=cells, singleSB=pairs, excessPower=str(shared/single),
                              roundedBits=[rounded_bits(shared, n), rounded_bits(single, n)])
    require(signed > 1, "signed comparison")
    expected["signedExcessPower"] = str(signed)
    expected["table7"] = table7(cert["table7"]["counts"])
    require(json.dumps(expected, sort_keys=True) == json.dumps(cert, sort_keys=True),
            "certificate disagrees with computed data")
    return expected


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.json")
    try:
        result = check(json.loads(path.read_text(), object_pairs_hook=unique_keys))
    except (ValueError, TypeError, KeyError, OSError) as err:
        sys.exit(f"REJECT: {err}")
    for side in ("positive", "misinformation"):
        print(side, result[side])
    print("PASS")
