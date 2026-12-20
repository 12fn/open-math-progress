#!/usr/bin/env python3
"""Standalone checker. Input is a JSON list of oriented dual triangulations."""
import json
import sys
from collections import defaultdict


def require(flag, reason):
    if not flag:
        raise ValueError(reason)


def verify(record):
    require(type(record) is dict and set(record) == {"n", "triangles"}, "record")
    n, faces = record["n"], record["triangles"]
    require(type(n) is int and n >= 4 and type(faces) is list
            and len(faces) == n, "order")
    # Triangle numbers are the primal vertices.  An ordered pair of
    # face labels identifies a dart and the triangle on its left.
    dart = {}
    link = defaultdict(dict)
    seen = set()
    for i, t in enumerate(faces):
        require(type(t) is list and len(t) == 3
                and all(type(x) is int for x in t) and len(set(t)) == 3, "triangle")
        key = tuple(sorted(t))
        require(key not in seen, "repeated triangle")
        seen.add(key)
        for j in range(3):
            x, y, z = t[j], t[j-2], t[j-1]
            require((x, y) not in dart, "repeated dart")
            dart[x, y] = i
            link[x][y] = z
    graph = [set() for _ in faces]
    for (x, y), i in dart.items():
        require((y, x) in dart, "unpaired edge")
        graph[i].add(dart[y, x])
    require(all(len(row) == 3 and i not in row for i, row in enumerate(graph)),
            "simple cubic graph")
    todo, reached = [0], {0}
    while todo:
        for j in graph[todo.pop()]:
            if j not in reached:
                reached.add(j)
                todo.append(j)
    require(len(reached) == n, "disconnected")
    require(len(link) - len(dart)//2 + n == 2, "Euler characteristic")
    # Following the corners around x gives a primal facial cycle.
    # On primal edges store the connections across hexagonal faces.
    tracks = defaultdict(list)
    pentagons = 0
    for x, succ in link.items():
        d = len(succ)
        require(d in (5, 6) and set(succ.values()) == set(succ), "face degree")
        start = y = next(iter(succ))
        rim = []
        for _ in range(d):
            rim.append(tuple(sorted((dart[x, y], dart[y, x]))))
            y = succ[y]
        require(y == start and len(set(rim)) == d, "split link")
        if d == 5:
            pentagons += 1
        else:
            for a, b in zip(rim[:3], rim[3:]):
                tracks[a].append(b)
                tracks[b].append(a)
    require(pentagons == 12, "pentagon count")
    # Strip paths from their ends. Distinct pairs in one hexagon have
    # separate connections, so repeated visits to that face are allowed.
    degree = {e: len(row) for e, row in tracks.items()}
    require(all(d <= 2 for d in degree.values()), "track degree")
    leaves = [e for e in degree if degree[e] == 1]
    while leaves:
        e = leaves.pop()
        if degree[e]:
            degree[e] = 0
            for f in tracks[e]:
                if degree[f]:
                    degree[f] -= 1
                    if degree[f] == 1:
                        leaves.append(f)
    require(not any(degree.values()), "railroad")
    return n


def check_suite(records):
    require(type(records) is list and records, "empty or invalid file")
    orders = [verify(r) for r in records]
    require(orders == [20, *range(24, 202, 2), 512, 2026], "suite coverage")
    return len(orders)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        with open("cert/spheres.json") as f:
            print("Verified", check_suite(json.load(f)), "tight fullerenes")
    elif sys.argv[1:] == ["-"]:
        data = json.load(sys.stdin)
        require(type(data) is list and data, "empty or invalid file")
        for entry in data:
            print("Verified tight fullerene of order", verify(entry))
    else:
        sys.exit("usage: python3 check.py [-]")
