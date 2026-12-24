"""A longer enumeration, about one minute: all 2-connected multigraphs with 6 vertices and degrees <= 6, and with 7 vertices
and degrees <= 4. Prints those whose Jacobian has exponent <= 6. Output: check/logs/more_graphs.log."""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from critgroups import jacobian, multigraphs, two_connected  # noqa: E402

for v, top in ((6, 6), (7, 4)):
    seen, found = 0, set()
    for E in multigraphs(v, top):
        if two_connected(v, E):
            seen += 1
            J = jacobian(v, E)
            if not J or J[-1] <= 6:
                found.add((J[-1] if J else 1, len(E), J))
    print(f"{v} vertices, degrees <= {top}: {seen} labelled graphs; exponent <= 6 (exponent, edges, group): {sorted(found)}", flush=True)
