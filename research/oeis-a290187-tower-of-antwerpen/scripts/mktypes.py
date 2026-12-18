# writes the list of "types" (sets of positions) used as endpoints of sub-tasks
import sys
from model import *
depth = int(sys.argv[1]) if len(sys.argv) > 1 else 1
L = [("I", [], 0), ("G", [], 1)]
for k in range(3): L.append(("F%d" % k, [], 2 + k))
if depth >= 1:
    for k in range(3):
        for a in TOWER[k]: L.append(("T%d_%d" % (k, a), [a], 2 + k))
if depth >= 2:
    for k in range(3):
        for a in TOWER[k]:
            for b in TOWER[k]: L.append(("U%d_%d_%d" % (k, a, b), [a, b], 2 + k))
for name, p, tail in L:
    print(name, len(p), *p, tail)
