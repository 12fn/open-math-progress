"""Mutants are made in memory. No editing originals.

With --source the archived 30-block designs of the catalogue are mutated too.
"""

from check import *


def reject(B, t, why, simple=True):
    try:
        verify(B, *t, simple=simple)
    except ValueError as e:
        require(e.args[0][0] == why, e)
        return
    raise RuntimeError("accepted mutant " + why)


def switch(B):
    # A 2 x 2 trade preserving block and treatment margins. The blocks
    # differ in at least two places, so at least one pair count changes.
    used = set(map(frozenset, B))
    for i, j in combinations(range(len(B)), 2):
        S, T = map(set, (B[i], B[j]))
        if len(S - T) < 2:
            continue
        for x in S - T:
            for y in T - S:
                U, W = (S - {x}) | {y}, (T - {y}) | {x}
                if U in used or W in used:
                    continue
                Z = B.copy()
                Z[i], Z[j] = sorted(U), sorted(W)
                return Z
    raise RuntimeError("no switch")


def run(source=False):
    G = targets()
    total = 0
    for name, t in instances(G):
        B = load(name)
        verify(B, *t)
        reject(switch(B), t, "pair")
        reject([B[0]] + B[:-1], t, "binary/simple")
        reject(B[1:], t, "block count")
        total += 1
    print(total, "each rejected a pair switch, duplicate and deletion")
    for b in [12, 30] if source else [12]:
        old = early() if b == 12 else archive(b, G[10, 6])
        for g, B in old.items():
            reject(switch(B), (10, 6, 5, b, G[10, 6][g]), "pair", False)
        print("earlier designs", b, len(old), "pair switches rejected")
    count = 0
    for p in (ROOT / "initial/cert").glob("*.json"):
        x = json.loads(p.read_text())
        v, q, k, b, g = [x[a] for a in ("v", "q", "k", "b", "graph")]
        if (v, q) in G:
            reject(switch(x["blocks"]), (v, q, k, b, G[v, q][g]), "pair")
            count += 1
    require(count == 20, "initial")
    print(count, "initial pair switches rejected")
    # Damaged graph database: preserve row sums and symmetry but duplicate an ID.
    bad = G[10, 6].copy()
    bad[19] = bad[22]
    try:
        spectral({(10, 6): bad})
    except ValueError as e:
        require(e.args[0][0] == "coverage", e)
    else:
        raise RuntimeError("accepted corrupted graph list")
    print("graph substitution rejected")


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--source"]), "the only option is --source")
    run(bool(sys.argv[1:]))
