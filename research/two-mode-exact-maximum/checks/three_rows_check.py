"""Compare three_rows.txt (the winners from three_rows.cpp) with the two older programs.

1. sizes 7 to 12 against the enumeration in small.txt
2. n = 1000 against examples.txt
3. every size 7 to 1200 against the rule for large n, as programmed in candidates.py:
   where does its list of at most four trees contain the winner?
"""
import os
import candidates as c

here = os.path.dirname(os.path.abspath(__file__))
rows = {}
for line in open(os.path.join(here, "three_rows.txt")):
    if line[0] != "#":
        n, *d = map(int, line.split())
        rows[n] = tuple(d)
assert sorted(rows) == list(range(7, 1201))
for n, d in rows.items():
    assert sum(d) == n+2 and d[1] >= 2 and d[2] >= 1

seen = 0
for line in open(os.path.join(here, "small.txt")):
    head, rest = line.split("(")
    m, n, _ = map(int, head.split())
    if m == 3 and n >= 7:
        cols = [int(x) for x in rest.split(")")[0].split(",")]
        shared = sorted(x for x in cols if x & (x-1))
        i, j = (1, 2) if shared == [3, 6] else (2, 1)     # which row comes second in the chain
        assert shared == ([3, 6] if i == 1 else [5, 6])
        deg = [sum(x >> r & 1 for x in cols) for r in (0, i, j)]
        assert tuple(deg) == rows[n], n
        seen += 1
assert seen == 6

text = open(os.path.join(here, "examples.txt")).read().split("m 3 n 1000 ")[1]
assert text.split("degrees ")[1].splitlines()[0] == "%d %d %d" % rows[1000]

c.S = 1 << 192
miss = []
for n, d in rows.items():
    best = None
    for s in c.candidates(3, n, *c.center(3, n)):
        try:
            v = c.path_score(3, n, s).lo
        except ArithmeticError:                          # outside the program's range (gap >= 3, degree >= 2)
            continue
        if best is None or v > best[0]:
            best = v, tuple(s)
    if best is None or best[1] != (d[0]-d[1], d[0]-d[2]):
        miss.append(n)
assert miss == [7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 54], miss
print("three rows: list agrees with small.txt (n=7..12) and examples.txt (n=1000)")
print("three rows: the programmed rule finds the winner at all n in 7..1200 except", *miss)
