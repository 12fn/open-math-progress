#!/usr/bin/env python3
"""Verify a list of impossible boundary degree words, in proof order."""
import json


def verify(proof):
    if type(proof) is not list:
        raise ValueError("expected proof list")
    ruled_out = set()

    def possible(word):
        # Conservative: True means not yet excluded.
        if len(word) == 2:
            return word == [1, 1]
        return (min(word) >= 2 and sum(word) >= 4*len(word)-6
                and tuple(word) not in ruled_out)

    for d in proof:
        if (type(d) is not list or len(d) < 3
                or any(type(x) is not int for x in d) or not possible(d)):
            raise ValueError("invalid or redundant proof line")
        # If the opposite vertex were internal, its entire star survives.
        exposed = [5, d[0]-1, *d[1:-1], d[-1]-1]
        if possible(exposed):
            raise ValueError("interior option not excluded")
        # For a boundary apex, compute the two sets of degrees at the apex
        # not yet excluded by earlier lines. They must not sum to its degree.
        for a in range(1, len(d)-1):
            left, right = d[:a], d[a+1:]
            left[0] -= 1
            right[-1] -= 1
            ls = {x for x in range(1, d[a]) if possible(left + [x])}
            rs = {y for y in range(1, d[a]) if possible(right + [y])}
            if any(x + y == d[a] for x in ls for y in rs):
                raise ValueError("boundary option not excluded")
        for step in (-1, 1):
            for k in range(len(d)):
                ruled_out.add(tuple(d[(k + j*step) % len(d)] for j in range(len(d))))
    if (4,)*6 not in ruled_out:
        raise ValueError("missing root")


if __name__ == "__main__":
    with open("cert/no22.json") as f:
        verify(json.load(f))
    print("Verified obstruction at order 22")
