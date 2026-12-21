"""Stand-alone exact checks of examples.json. Does not import schedule.py."""
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import ceil
import json


def require(condition):
    if not condition:
        raise ValueError("certificate rejected")


def words(m, h):
    # One representative for each partition of the rank positions into bins.
    for a in product(range(1, m + 1), repeat=h):
        if tuple(dict.fromkeys(a)) == tuple(range(1, max(a) + 1)):
            yield a


@lru_cache(maxsize=50000)
def det(mat):
    if not mat:
        return 1
    return sum((-1)**j * c * det(tuple(r[:j] + r[j+1:] for r in mat[1:]))
               for j, c in enumerate(mat[0]) if c)


@lru_cache(maxsize=16)
def tests(m, h):
    """Choose a support of positive size differences and tight offline bins."""
    out = {(Q(0),) * h}
    for a in words(m, h):
        bins = range(1, max(a) + 1)
        counts = [[a[:k+1].count(i) for k in range(h)] for i in bins]
        for s in range(1, len(bins) + 1):
            for ranks in combinations(range(h), s):
                for active in combinations(counts, s):
                    mat = tuple(tuple(row[k] for k in ranks) for row in active)
                    d = det(mat)
                    if not d:
                        continue
                    # Cramer's rule. These coordinates are jumps, not job sizes.
                    jumps = [det(tuple(row[:j] + (1,) + row[j+1:] for row in mat))
                             for j in range(s)]
                    if d < 0:
                        d, jumps = -d, [-x for x in jumps]
                    if min(jumps) <= 0:
                        continue
                    pairs = list(zip(ranks, jumps))
                    if any(sum(row[k]*x for k, x in pairs) > d for row in counts):
                        continue
                    out.add(tuple(Q(sum(x for k, x in pairs if k >= j), d) for j in range(h)))
    return sorted(out)


def audit(c):
    m, k = c["m"], c["k"]
    r, upper = Q(c["lower"]), Q(c["upper"])
    a, period, f = tuple(c["source"]), c["period"], list(map(Q, c["shares"]))
    n, h = len(period), len(a)
    kind = c["method"]
    require(kind in {"finite", "fluid", "rounded"} and m > 0 and k > 0 and n > 0)
    require(all(1 <= i <= m for i in (*a, *period)))
    require(len(f) == m and min(f) >= 0 and sum(f) == 1)
    for i, x in enumerate(f, 1):
        require(period.count(i) == n*x)
        require(all(period[:j].count(i) <= ceil(j*x) for j in range(n)))
    if kind == "finite":
        require(k+n == h)
        require(all(a[k:].count(i) == n*x for i, x in enumerate(f, 1)))
        require(upper == r + Q(m, k+1) + max(f)*Q(m*(k+m-1), h+m-1))
    else:
        require(k == h)
        require(upper == r + Q(m, k+1) + (Q(m, n) if kind == "rounded" else 0))
    vertices = tests(m, h)
    for b in words(m, h):
        # Test whether all loads could be strictly less than r. At the
        # reported word also check non-strict feasibility and the actual f.
        strict = True
        limits = [r / m] * m  # all-zero instance
        for p in vertices:
            loads = [Q(0)] * m
            for i, x in zip(b, p):
                loads[i-1] += x
            high = max(loads)
            if high >= r:
                strict = False
                if b != a:
                    break
            if b == a:
                require(high <= r)
            if kind != "finite":
                residual = m - sum(p)
                if b == a:
                    require(all(y + x*residual <= upper - Q(m, k+1)
                                for y, x in zip(loads, f)))
                if residual:
                    limits = [min(u, (r - y) / residual) for u, y in zip(limits, loads)]
        if kind != "finite":
            strict &= sum(limits) > 1
            if b == a:
                require(sum(limits) >= 1)
        require(not strict)
    require(tuple(dict.fromkeys(a)) == tuple(range(1, max(a)+1)))
    return len(vertices)


if __name__ == "__main__":
    with open("examples.json") as file:
        certs = json.load(file)
    require(len(certs) == 11)
    for cert in certs:
        count = audit(cert)
        print(cert["method"], cert["m"], len(cert["source"]), cert["lower"],
              "vertices", count, flush=True)
    for key, change in [
            ("lower", lambda _: "5/4"), ("lower", lambda _: "3/2"),
            ("upper", lambda _: "1"), ("source", lambda a: [1]*len(a)),
            ("shares", lambda f: list(reversed(f))),
            ("period", lambda w: sorted(w, reverse=True))]:
        bad = deepcopy(certs[5])
        bad[key] = change(bad[key])
        try:
            audit(bad)
        except ValueError:
            continue
        raise RuntimeError("accepted mutation of " + key)
    print("11 certificates verified, 6 mutations rejected")
