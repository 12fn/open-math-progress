"""pr(GP(3k,k)) = 7k (k odd), 7k+1 (k even).

First the finite check that the proof uses, on the table columns.txt (row t: the regular digits, then the
digits for the last column if they differ). Then, as an extra test, whole graphs for all k up to 500."""
from math import gcd
from graphs import petersen, coprime

rows = [line.split() for line in open('columns.txt')]
assert len(rows) == 30 and all(len(r) == 1+t % 2 for t, r in enumerate(rows))

def column(t, last):
    r = rows[t % 30]
    return [7*t+int(c) for c in (r[-1] if last else r[0])]

for t in range(30):
    for last in (False, True):
        d = [x-7*t for x in column(t, last)]
        assert len(set(d)) == 6 and min(d) >= 1 and max(d) <= 7+(last and t % 2)
        # places of the even labels: v_t and one u, or two v and one u, or (last column, t odd) one v and one u
        assert [x % 2 for x in column(t, last)][:3] == ([1, 0, 1] if last and t % 2 else [1, 0, 0] if t % 2 else [0, 1, 1])
        assert sum(x % 2 == 0 for x in column(t, last)[3:]) == 1
assert column(0, False)[:3] == [2, 1, 3]
pairs, closing, gaps = set(), 0, set()
for t in range(1, 31):
    a, b, c = column(t-1, False)[:3]
    for last in (False, True):
        x, y, z, p, q, r = column(t, last)
        for e in ((x, p), (y, q), (z, r), (p, q), (q, r), (r, p), (a, x), (b, y), (c, z)):
            assert gcd(*e) == 1 and 1 <= abs(e[0]-e[1]) <= 10
            pairs.add((t, last and t % 2 == 1)+e)
            gaps.add(abs(e[0]-e[1]))
    for l, first in ((x, 1), (y, 3), (z, 2)):
        assert gcd(l, first) == 1
        closing += 1
print('table: 30 rows,', len(pairs), 'pairs inside and between columns, differences', min(gaps), 'to', max(gaps),
      'and', closing, 'closing pairs: all coprime')

edges = 0
for k in range(1, 501):
    cols = [column(t, t == k-1) for t in range(k)]
    labels = [cols[t][3*ring+j] for ring in (0, 1) for j in range(3) for t in range(k)]
    e = petersen(3*k, k)
    assert coprime(labels, e, 7*k+(k+1) % 2)
    edges += len(e)
print('whole graphs GP(3k,k) for k = 1 to 500:', edges, 'edges, all coprime, largest label as claimed')
