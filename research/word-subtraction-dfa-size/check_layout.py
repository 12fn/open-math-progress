#!/usr/bin/env python3
"""Verify the finite certificate for the unary proof. Python 3, standard library.
No generation, search, or imports from the formal proof or scout.
"""
import itertools
import json
from pathlib import Path
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def verify(c):
    b, anchors, gates = c["block"], c["anchors"], c["gates"]
    require(b == 200 and anchors == [0, 1, 4], "anchor data")
    require(gates == dict(zip("ABPCEDGX", [40, 69, 88, 94, 132, 156, 170, 188])),
            "gate offsets")
    active = set(anchors) | set(gates.values())
    require(len(active) == 11 and active <= set(range(b)), "invalid sites")
    require({x for x in active if (x+1) % b in active} == {0}, "adjacent sites")
    base = c["base"]
    require(len(base) == 108 and base == sorted(set(base)), "base length or order")
    require(all(type(x) is int and 0 < x < b for x in base), "base move bounds")
    # Classify each possible short deletion directly, including wraparound.
    for s in range(b):
        hits = [y for y in active if (y-s) % b in active]
        require((s in base) == (not hits), f"wrong base membership for {s}")
    # No borrowing from the preceding block is allowed for this test.
    for r in set(range(b)) - active:
        require(any(r-s in anchors for s in base), f"no cover at {r}")

    incoming = {y: [] for y in gates.values()}
    fixed, linear = base.copy(), []
    residues = set(base)
    for x, y, lag in c["wires"]:
        require(y in incoming and x in active, "wrong endpoint")
        require(lag == "n" or (type(lag) is int and lag in [0, 1]), "wrong lag")
        intercept = y-x
        if lag == "n":
            linear.append(intercept)
            minimum = b + intercept
        else:
            minimum = b*lag + intercept
            fixed.append(minimum)
        require(minimum > 0, "nonpositive deletion")
        # For all n, a deletion from any active site reaching another
        # active site must realize this one ordered pair.
        s = minimum % b
        actual = [(int((r-s) % b), r) for r in active if (r-s) % b in active]
        require(actual == [(x, y)], f"ambiguous wire {x} -> {y}")
        require(s not in residues, "two moves with same residue")
        residues.add(s)
        incoming[y].append((x, lag))

    # Regard the four inputs from older blocks as independent. Test each
    # gate, including startup and the bit that is read by the DFA argument.
    for z, old_p, prev_d, old_x in itertools.product((False, True), repeat=4):
        external = {(0, 1): z, (88, "n"): old_p, (156, 1): prev_d, (188, "n"): old_x}
        values = {a: True for a in anchors}
        for y in sorted(incoming):
            args = [values[x] if lag == 0 else external[(x, lag)]
                    for x, lag in incoming[y]]
            values[y] = not any(args)
        pulse = not z or old_p
        carry = pulse or prev_d
        expected = dict(A=not z, B=not pulse, P=pulse, C=not carry, E=not old_x,
                        D=carry and old_x, G=not (carry or old_x), X=carry != old_x)
        require(all(values[gates[name]] == value for name, value in expected.items()),
                "Boolean gate mismatch")
    require(len(fixed)+len(linear) == c["card"] == 122, "cardinality")
    require(max(fixed) == c["maximum_fixed"] == 240, "constant maximum")
    require([b, max(linear)] == c["maximum_variable_slope_intercept"] == [200, -18],
            "linear maximum")
    require([b*len(linear), sum(fixed)+sum(linear)] == c["sum_slope_intercept"]
            == [600, 11571], "total length")


if __name__ == "__main__":
    default = Path(__file__).with_name("certificates") / "layout.json"
    try:
        verify(json.loads((Path(sys.argv[1]) if len(sys.argv) > 1 else default).read_text()))
    except (OSError, KeyError, IndexError, TypeError, ValueError) as exc:
        sys.exit(f"REJECT layout: {exc}")
    print("PASS layout: base, cover, unique pairs, delays, truth tables, exact sizes")
