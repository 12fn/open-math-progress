"""Standalone verifier of the ordered cyclic witnesses. Only stdlib needed."""
import json
import sys
from pathlib import Path


def require(test, msg):
    if not test:
        raise ValueError(msg)


def no_duplicate_keys(pairs):
    require(len(dict(pairs)) == len(pairs), "duplicate field")
    return dict(pairs)


def check(n, file):
    require(n in (5, 7), "wrong problem")
    data = json.loads(file.read_text(), object_pairs_hook=no_duplicate_keys)
    require(type(data) is dict and set(data) == {"order","cycles"}, "schema")
    require(type(data["order"]) is int and data["order"] == n, "order")
    # Color every unordered edge independently by the unique modular midpoint.
    vertices = set(range(n+1))
    parties = set(range(n))
    edges = {}
    for s in vertices:
        colors = set()
        for t in vertices - {s}:
            if max(s,t) == n:
                c = min(s,t)
            else:
                candidates = [k for k in parties if (s+t-2*k) % n == 0]
                require(len(candidates) == 1, "midpoint")
                c = candidates[0]
            require(c not in colors, "duplicated incident color")
            colors.add(c)
            edges[s,t] = c
        require(colors == parties, "missing partner")
    require(all(edges[u,v] == edges[v,u] for u,v in edges), "asymmetry")
    need = {(a,b) for a in parties for b in parties if a != b}
    require(type(data["cycles"]) is list, "cycles type")
    for row in data["cycles"]:
        require(type(row) is list and len(row) == 3, "cycle record")
        a,b,w = row
        require(type(a) is int and type(b) is int and (a,b) in need, "ordered pair")
        need.remove((a,b))
        require(type(w) is list and all(type(v) is int for v in w), "word")
        require(len(w) == n+1 and set(w) == vertices and len(w) >= 6, "vertices")
        require(w[0] == n, "anchor")
        for r,u in enumerate(w):
            v = w[(r+1) % len(w)]
            require(edges[u,v] == (b if r%2 else a), "edge color")
    require(not need, "missing ordered pairs")
    print(f"K{n+1} verified {n*(n-1)} ordered pairs, all Hamiltonian")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for size in (5,7):
            check(size, Path(f"certificates/K{size+1}.json"))
    elif len(sys.argv) == 3:
        check(int(sys.argv[1]), Path(sys.argv[2]))
    else:
        raise SystemExit("usage: python3 check.py [5|7 file]")
