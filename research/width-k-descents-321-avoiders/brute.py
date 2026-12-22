"""Enumerate both avoidance classes directly before reading the recurrence."""
from itertools import permutations, combinations
from pathlib import Path
from runpy import run_path


def scan(n):
    counts = {k: [0]*(max(0, n-k)+1) for k in range(1, n+2)}
    reverse = {k: a.copy() for k, a in counts.items()}
    triples = list(combinations(range(n), 3))
    for p in permutations(range(1, n+1)):
        dec = inc = False
        for i, j, l in triples:
            if p[i] > p[j] > p[l]:
                dec = True
            if p[i] < p[j] < p[l]:
                inc = True
            if dec and inc:
                break
        if dec and inc:
            continue
        for k in counts:
            d = sum(p[i] > p[i+k] for i in range(n-k))
            if not dec:
                counts[k][d] += 1
            if not inc:
                reverse[k][d] += 1
    for k in counts:
        assert counts[k] == reverse[k][::-1]
    return counts


data = [scan(n) for n in range(9)]
rows = run_path(str(Path(__file__).with_name('recursion.py')))['rows']
for width in range(1, 10):
    for n, row in enumerate(rows(width, 8)):
        if width in data[n]:
            assert data[n][width] == row
print('Both classes agree for lengths 0 through 8, widths 1 through n+1.')
print('n=8', data[8])
