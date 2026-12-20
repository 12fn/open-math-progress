"""Emit redundant cycle witnesses for the two target instances."""
import itertools
import json
from pathlib import Path

for n in (5, 7):
    match = []
    for a in range(n):
        edges = [(a, n)] + [((a - i) % n, (a + i) % n)
                             for i in range(1, (n+1)//2)]
        match.append({p:q for u,v in edges for p,q in [(u,v),(v,u)]})
    records = []
    for i, j in itertools.permutations(range(n), 2):
        path = [n]
        while True:
            v = match[[i,j][(len(path)-1) % 2]][path[-1]]
            if v == n:
                break
            if v in path:
                raise ValueError("invalid orbit")
            path.append(v)
        records.append([i, j, path])
    doc = {"order": n, "cycles": records}
    out = Path("certificates") / f"K{n+1}.json"
    out.write_text(json.dumps(doc, separators=(',', ':')).replace(']],', ']],\n')+'\n')
