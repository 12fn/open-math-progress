"""Regenerate the six explicit boards and paths. Only the search uses scout."""
from functools import lru_cache
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent


def route(t, marked, p, q):
    for orientation, ((a, c), (b, d)) in enumerate([(p, q), (q, p)]):
        w = (d - c) % t
        if 2*w > t:
            continue

        @lru_cache(None)
        def back(i, j):
            if i == j == 0:
                return 0
            if (i, j) != (abs(b-a), w):
                if (a + (i if b >= a else -i), (c+j) % t) in marked:
                    return None
            if i:
                n = back(i-1, j)
                if n is not None:
                    return n * 2
            if j:
                n = back(i, j-1)
                if n is not None:
                    return 2*n+1
            return None

        n = back(abs(b-a), w)
        if n is not None:
            return 2*n+orientation
    raise ValueError((t, p, q))


def small(t):
    from small import find
    rows = find(t)[0]
    if len(rows[0]) < 3:
        rows.reverse()
    marks = sorted((a, c) for a, r in enumerate(rows) for c in r)
    mask = sum(1 << (a*t+c) for a, c in marks)
    marked = set(marks)
    paths = [[route(t, marked, p, q) for q in marks[i+1:]]
             for i, p in enumerate(marks)]
    return dict(points=marks, mask=mask, paths=paths)


def lean(data):
    s = 'import Check\nnamespace Cylinder.Cert\nset_option maxHeartbeats 4000000\n'
    for t, board in data.items():
        marks = [tuple(p) for p in board['points']]
        codes = ',\n  '.join(map(str, board['paths']))
        s += f"""
theorem small{t} (s : ℕ) : Exact s {t} (min (3*s) (2*{t})) :=
  sound (t := {t}) (mask := {board['mask']})
    (ps := {marks})
    (vs := [\n  {codes}]) (by decide +kernel) s
"""
    s += '\nend Cylinder.Cert\n'
    return s


if __name__ == '__main__':
    if sys.argv[1:] == ['--search']:
        sys.path.insert(0, str(ROOT / 'scout'))
        data = {str(t): small(t) for t in range(12, 18)}
        (ROOT/'certificates.json').write_text(json.dumps(data, separators=(',', ':'))+'\n')
    else:
        data = json.loads((ROOT/'certificates.json').read_text())
    (ROOT/'lean'/'Small.lean').write_text(lean(data))
