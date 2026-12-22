"""Exact standalone verifier for certificate.json. No graph or numeric packages."""
import json
import re
import sys
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def decimal(s, places):
    need(type(s) is str and re.fullmatch(r"[0-9]\.\d{%d}" % places, s, re.ASCII),
         "invalid decimal")
    return Q(s)


def tree(name, parent):
    need(type(parent) is list and len(parent) == 10 and parent[0] is None, "root")
    children = [[] for _ in parent]
    for i, j in enumerate(parent[1:], 1):
        need(type(j) is int and 0 <= j < 10 and (j < 3) != (i < 3), "bipartition")
        children[j].append(i)
    order = [0]
    for i in order:  # A vertex has only one parent, so cannot be reached twice.
        order.extend(children[i])
    need(len(order) == 10, "disconnected")
    if name == "H":
        need(len(children[0]) == 7 and max(map(len, children[3:])) == 1, "balance")
    else:
        need([len(children[i]) for i in order] == [6] + [1] + [0]*5 + [1,1,0],
             "rooted path and leaves (branch first)")
    return children, order


def endpoint(r, children, order):
    # Ratios to the parent. The root instead supplies the secular residual.
    ratio = {}
    for i in reversed(order):
        den = r - sum(ratio[j] for j in children[i])
        if i:
            need(den > 0, "nonpositive denominator")
            ratio[i] = 1 / den
    v = [Q(1)] * len(order)
    for i in order:
        for j in children[i]:
            v[j] = v[i] * ratio[j]
    return den, v


def sqrt_floor(a):
    scale = 10**16
    return Q(isqrt(int(a * scale**2)), scale)


def verify_one(name, data):
    need(set(data) == {"parent", "rho", "scores"}, "fields")
    children, order = tree(name, data["parent"])
    lo, hi = (decimal(x, 14) for x in data["rho"])
    need(0 < lo < hi, "rho order")
    f_lo, upper = endpoint(lo, children, order)
    f_hi, lower = endpoint(hi, children, order)
    need(f_lo < 0 < f_hi, "root not bracketed")
    need(all(0 < l <= u < 1 for l, u in zip(lower[1:], upper[1:])), "peak")
    norm_lo = sqrt_floor(sum(x*x for x in lower))
    norm_hi = sqrt_floor(sum(x*x for x in upper)) + Q(1, 10**16)
    scales = [(norm_lo, norm_hi), (1, 1), (sum(lower), sum(upper))]
    intervals = []
    for n in (10, 3):
        for a, b in scales:
            intervals.append(((n - sum(upper[:n])) / b, (n - sum(lower[:n])) / a))
    need(len(data["scores"]) == 6, "score count")
    half = Q(1, 2 * 10**8)
    for (l, u), printed in zip(intervals, data["scores"]):
        m = decimal(printed, 8)
        need(m-half < l <= u < m+half, "score rounding")
    return intervals


def verify(data):
    need(set(data) == {"H", "T"}, "graph names")
    t, h = (verify_one(name, data[name]) for name in ("T", "H"))
    for (l, _), (_, u) in zip(t, h):
        need(l > u, "overlap")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("certificate.json")
    cert = json.loads(path.read_text())
    verify(cert)
    print("Verified: full (Euclidean, max, sum), then first part (Euclidean, max, sum)")
    for name in ("T", "H"):
        print(name, *cert[name]["scores"])
