#!/usr/bin/env python3
"""Corruptions in memory only. Fails if any intended rejection is missed."""
from copy import deepcopy
import json

import check
import check22


def reject(test, data, why):
    try:
        test(data)
    except ValueError as exc:
        if str(exc) == why:
            print("Rejected:", why)
            return
        raise
    raise RuntimeError("accepted corruption: " + why)


def belt():
    # A genuine fullerene: two concentric pentagonal rings at each end,
    # sharing the outer ring. Its five equatorial hexagons form a railroad.
    triangles = []
    for pole in (5, 11):
        for j in range(5):
            k = (j + 1) % 5
            a, b = pole+1+j, pole+1+k
            for t in [[pole, a, b], [b, a, j], [b, j, k]]:
                triangles.append(t if pole == 5 else t[::-1])
    return {"n": 30, "triangles": triangles}


if __name__ == "__main__":
    with open("cert/spheres.json") as f:
        data = json.load(f)
    check.check_suite(data)
    reject(check.check_suite, data[1:], "suite coverage")
    first = data[0]
    for why in ("order", "triangle", "repeated triangle", "repeated dart"):
        item = deepcopy(first)
        ts = item["triangles"]
        if why == "order":
            item["n"] += 2
        if why == "triangle":
            ts[0][0] = ts[0][1]
        if why == "repeated triangle":
            ts[1] = ts[0]
        if why == "repeated dart":
            ts[0].reverse()
        reject(check.verify, item, why)
    data[data.index(next(r for r in data if r["n"] == 30))] = belt()
    reject(check.check_suite, data, "railroad")
    with open("cert/no22.json") as f:
        proof = json.load(f)
    check22.verify(proof)
    reject(check22.verify, proof[:-1], "missing root")
    reject(check22.verify, proof[-1:], "interior option not excluded")
    reject(check22.verify, [[2, 2, 2]] + proof, "boundary option not excluded")
