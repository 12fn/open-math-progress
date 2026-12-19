"""Standalone lower-bound checker. Python 3, no packages needed."""
from itertools import combinations
from math import comb
from pathlib import Path
import sys

def verify(n, size, filename):
    # Ordered compositions, built by adjoining the first part.
    row = [{1}]
    for r in range(1, n+1):
        row.append({comb(r, p)*y for p in range(1, r+1) for y in row[r-p]})
    w = list(map(int, Path(filename).read_text().split()))
    if len(w) != size or len(set(w)) != size or not set(w) <= row[n]:
        raise ValueError("wrong size, duplicate or outside the universe")
    differences = set()
    for a,b in combinations(w, 2):
        d = abs(a-b)
        if d in differences:
            raise ValueError("repeated positive difference")
        differences.add(d)
    print(f"OK n={n} universe={len(row[n])} size={size} differences={len(differences)}")

if __name__ == '__main__':
    n, k, path = sys.argv[1:]
    verify(int(n), int(k), path)
