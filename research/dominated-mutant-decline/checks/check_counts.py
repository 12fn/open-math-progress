"""Independently verify the aggregate coefficient counts for N=2..23.

All polynomials use explicit four-tuples of exponents. Only multiplication
by linear forms is needed. No search program or algebra package is used.
"""
import json
from pathlib import Path
import sys

ONE = {(0, 0, 0, 0): 1}
DEFAULT = Path(__file__).parent / "counts.json"


def multiply(p, form):
    out = {}
    for i, c in enumerate(form):
        if c:
            for key, v in p.items():
                t = key[:i] + (key[i]+1,) + key[i+1:]
                out[t] = out.get(t, 0) + v*c
    return out


def forms(order, n):
    # Variables from top to bottom: largest minus next, ..., smallest.
    def linear(u, k, v, l):
        return tuple(k*(order.index(u) <= i) + l*(order.index(v) <= i)
                     for i in range(4))
    return [(linear("a", i-1, "b", n-i), linear("c", i, "d", n-i-1))
            for i in range(1, n)]


def cleared(main, other):
    # Work backwards. Tail starting at k is 1 + (g_k/f_k) tail_{k+1}.
    top = bottom = ONE
    for f, g in reversed(main):
        bottom = multiply(bottom, f)
        top = multiply(top, g)
        for t, v in bottom.items():
            top[t] = top.get(t, 0) + v
    for f, _ in other:
        top = multiply(top, f)
    return top


def check(path):
    cert = json.loads(Path(path).read_text())
    if sorted(cert) != ["cadb", "cdab", "dbca"]:
        raise ValueError("wrong set of orders")
    for order in sorted(cert):
        pos = neg = 0
        for n in range(2, 24):
            old, new = forms(order, n), forms(order, n+1)
            gap = cleared(new, old)
            for t, v in cleared(old, new).items():
                gap[t] = gap.get(t, 0) - v
            p = sum(v > 0 for v in gap.values())
            q = sum(v < 0 for v in gap.values())
            if not p or q or any(sum(t) != 2*n-1 for t in gap):
                raise ValueError((order, n, p, q))
            pos += p
            neg += q
        if cert[order] != [pos, neg]:
            raise ValueError(f"count mismatch for {order}: got {pos}, {neg}")
        print(order, "N=2..23", pos, "positive,", neg, "negative")


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) > 1 else DEFAULT)
