import json
import sys

from exact import solve

cases = [(1, ()), (2, ()), (3, ()), (2, (2, 2)), (3, (3, 3, 2)),
         (3, (3, 2, 1, 2)), (4, (2, 2, 2, 2)), (3, (2, 3, 1, 1, 3, 2))]
certs = []
for m, prescribed in cases:
    plan = solve(m, prescribed)
    word = plan.prefix + plan.period*3
    if tuple(plan.label(j+1) for j in range(len(word))) != word:
        raise RuntimeError("indexing mismatch")
    certs.append(plan.record())
json.dump(certs, sys.stdout, indent=2)
print()
