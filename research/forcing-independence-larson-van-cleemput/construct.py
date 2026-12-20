"""Produce the path construction from six cliques. No graph search."""
from itertools import combinations, product, pairwise
import json

parts = [(0, 1), (2,), (3, 4), (5, 6), (7,), (8, 9)]
within = [e for part in parts for e in combinations(part, 2)]
across = [e for x, y in pairwise(parts) for e in product(x, y)]
patterns = [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 3, 5)]
triples = [t for p in patterns for t in product(*(parts[i] for i in p))]
print(json.dumps(dict(n=10, edges=sorted(within + across), connected=True,
                      maximum_degree=4, alpha=3, f=3, anti_core=[], maximum=sorted(triples),
                      maximal_smaller=[[2, 7]]), indent=2))
