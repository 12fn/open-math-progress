"""Reconstruct the separate 12-vertex lead from the shortlist description."""
from itertools import product
import json

matching = [(i, i + 1) for i in range(0, 12, 2)]
cross = [(i, j) for i in range(6) for j in range(6, 12) if (i, j) != (0, 6)]
triples = list(product(*matching[:3])) + list(product(*matching[3:]))
print(json.dumps(dict(n=12, edges=sorted(matching + cross), connected=True,
                      maximum_degree=7, alpha=3, f=3, anti_core=[], maximum=triples,
                      maximal_smaller=[[0, 6]]), indent=2))
