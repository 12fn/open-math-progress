"""Direct subset search with ray tracing on boards up to side four."""
from itertools import combinations
from pathlib import Path

# Load the program to compare with, without depending on the import path.
module = {'__name__': 'brute'}
exec(Path(__file__).with_name('brute.py').read_text(), module)


def safe(n, queens, pawns):
    for a, b in queens:
        for u, v in ((0,1), (1,-1), (1,0), (1,1)):
            r, c = a+u, b+v
            while 0 <= r < n and 0 <= c < n:
                if (r,c) in queens:
                    return False
                if (r,c) in pawns:
                    break
                r += u
                c += v
    return True


for n in range(1, 5):
    cells = [(r,c) for r in range(n) for c in range(n)]
    for m in range(((n+1)//2)**2+1):
        legal = set()
        for queens in combinations(cells, m):
            rest = set(cells).difference(queens)
            if not safe(n, queens, rest):
                continue
            legal.add(queens)
            raw = next(k for k in range(len(rest)+1)
                       if any(safe(n, queens, p) for p in combinations(rest,k)))
            assert raw == module['min_pawns'](module['gaps'](n, queens))
        rows = list(module['placements'](n, m))
        assert set(rows) == legal and len(rows) == len(legal)
        print('n', n, 'm', m, 'checked legal sets', len(rows))
