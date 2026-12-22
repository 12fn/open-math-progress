"""The complete labeling of S_2 x P_12 on the README page, and a full book for each width."""
from math import gcd, prod

def usable(m, r, x):
    y = [m*r+t for t in x]
    return all(gcd(i, t) == 1 for i, t in enumerate(y, 1)) and all(gcd(s, t) == 1 for s, t in zip(y, y[1:]))

def book(m, n):
    lines = [tuple(map(int, s.split())) for s in open('rows%d' % m)]
    rows = [list(range(1, m+1))]
    for r in range(1, n+1):
        rows.append([m*r+t for t in next(x for x in lines if usable(m, r, x))])
    assert sorted(t for row in rows for t in row) == list(range(1, m*(n+1)+1))
    edges = [(row[i], row[i+1]) for row in rows for i in range(m-1)]
    edges += [(i+1, row[i]) for row in rows[1:] for i in range(m)]
    assert len(edges) == (n+1)*(m-1)+n*m and all(gcd(s, t) == 1 for s, t in edges)
    return rows

for row in book(12, 2):
    print(*row)
natural = list(range(1, 13))
print('rows of width 12 in which the natural order works, up to 385:',
      sum(usable(12, r, natural) for r in range(1, 386)))
for m in range(8, 17):
    book(m, 2500)
print('S_2500 x P_m has a prime vertex labeling for m = 8, ..., 16')
