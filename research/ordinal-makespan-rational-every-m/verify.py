"""Audit finite lower and infinite upper certificates independently of exact.py."""

from copy import deepcopy
from fractions import Fraction as Q
from itertools import product
import json

from base.verify import tests, require


def audit(rec):
    m, h, r = rec["m"], rec["horizon"], Q(rec["ratio"])
    inp = tuple(rec["prescribed"])
    a, b = tuple(rec["prefix"]), tuple(rec["period"])
    cuts, f = rec["cuts"], list(map(Q, rec["slopes"]))
    require(0 < m and 1 <= h <= len(a) and len(inp) <= h)
    require(a[:len(inp)] == inp and len(b) > 0)
    require(all(1 <= i <= m for i in a+b))
    require(len(cuts) == len(f) == m and min(f) >= 0)
    require(all(0 <= t <= h for t in cuts))

    # A strict improvement would have all loads < r and strict capacity
    # inequalities on every machine, with some shares summing to 1.
    packings = tests(m, h)
    for tail in product(range(1, m+1), repeat=h-len(inp)):
        word = inp + tail
        limits = [r/m] * m
        for p in packings:
            d = m - sum(p)
            loads = [Q(0)] * m
            for x, label in zip(p, word):
                loads[label-1] += x
            if max(loads) >= r:
                break
            if d > 0:
                limits = [min(u, (r-y)/d) for u, y in zip(limits, loads)]
        else:
            require(sum(limits) <= 1)

    # Direct verification of (1) at the cuts, followed by (3) on the
    # preperiod and one period. Later periods follow by the increment.
    for i, (t, u) in enumerate(zip(cuts, f), 1):
        for p in (tests(m, t) if t else [()]):
            load = sum(x for x, label in zip(p, a) if label == i)
            require(load + u*(m-sum(p)) <= r)
        for k in range(t, len(a+b)+1):
            require((a+b)[t:k].count(i) <= u*(k-t))
        require(b.count(i) <= u*len(b))


if __name__ == "__main__":
    with open("examples.json") as file:
        examples = json.load(file)
    require(len(examples) >= 6)
    for cert in examples:
        audit(cert)
        print(cert["m"], cert["prescribed"], cert["ratio"], "verified")
    require(examples[2]["m"] == 3 and not examples[2]["prescribed"])
    for key, change in [("ratio", "4/3"), ("ratio", "3/2"), ("horizon", 1),
                        ("slopes", ["1/2"]*3), ("prefix", [1, 1, 1, 1]),
                        ("period", [1]*5), ("period", [1, 2, 2, 3, 3])]:
        bad = deepcopy(examples[2])
        bad[key] = change
        try:
            audit(bad)
        except ValueError:
            continue
        raise RuntimeError(f"accepted mutation {key} = {change}")
    print("7 mutations rejected")
