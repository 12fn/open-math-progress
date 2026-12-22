"""Verify full circles, using only the definition with the stated row encoding."""
from collections import Counter
import itertools
import sys

def check(n, row):
    m = n-1
    if len(row) != m or any(x not in range(m) for x in row):
        raise ValueError(f"bad row at order {n}")
    circle = []
    for r in range(m):
        circle.append(m)
        circle.extend((v+r)%m for v in row)
    expected = Counter(itertools.permutations(range(n),2))
    for d in (1,2,3):
        counts = Counter((a,circle[(i+d)%len(circle)]) for i,a in enumerate(circle))
        if counts != expected:
            raise ValueError(f"order {n}, lag {d}, extra pairs {list((counts-expected).keys())[:3]}")

def readcert(path, first, last):
    with open(path) as f:
        rows = [list(map(int,line.split())) for line in f]
    if [r[0] for r in rows] != list(range(first,last+1)):
        raise ValueError("wrong order list")
    return [(r[0],r[1:]) for r in rows]

if __name__ == "__main__":
    for n,row in readcert(sys.argv[1],int(sys.argv[2]),int(sys.argv[3])):
        check(n,row)
        print(n, n*(n-1), "positions passed")
