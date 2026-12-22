"""Forward coefficient calculation using the paper's convolution and tail formulas."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / 'certificates'


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * a * det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]))


def forward(wx, wy, N):
    def pmf(w):
        return [F(t, sum(w)) for t in w] + [F(0)] * (N+5)
    x = pmf(wx)
    if wy:
        y = pmf(wy)
        s = [sum(x[i]*y[t-i] for i in range(t+1)) for t in range(N+5)]
        m = 0 if s[0] else 1
        d = 4-m
        A = sum(s[:3])+sum(x[3:])*y[0]+sum(x[2:])*y[1]
        L = sum(s[:2])+sum(x[2:])*y[0]
        ell = [F(1), A, L, s[0]][:d]
        k = d-1
    else:
        d = k = 2
        s, m = x, 0
    v = [[F(i == j) for j in range(k)] for i in range(k)]
    if wy:
        v.append([-a/ell[-1] for a in ell[:-1]])
    for r in range(d, N+d):
        row = []
        for j in range(k):
            num = v[r-d][j] - sum(s[r+m-i]*v[i][j] for i in range(1, r))
            if wy:
                num += (x[r+m-1]*y[0] + x[r+m-2]*y[1])*v[1][j]
                num += x[r+m-2]*y[0]*v[2][j]
            row.append(num/s[m])
        v.append(row)
    for n in range(N+1):
        mat = ([[r[j]-v[n][j] for j in range(k)] for r in v[n+1:n+d]]
               if wy else v[n:n+d])
        yield mat, str(det(mat))


def grid():
    for w in product(range(3), repeat=4):
        yield [1, *w], []
    for x0, y0 in [(1, 1), (0, 1), (1, 0)]:
        for w in product(range(2), repeat=5):
            x, y = [x0, 1, *w[:3]], [y0, 1, *w[3:]]
            if sum(F(i*t, sum(z)) for z in (x, y) for i, t in enumerate(z)) < 4:
                yield x, y


if __name__ == '__main__':
    mat, D = next(forward([1], [1], 0))
    witness = dict(X=[1], Y=[1], n=0, matrix=[[str(t) for t in r] for r in mat], D=D)
    (OUT/'witness.json').write_text(json.dumps(witness, indent=2)+'\n')
    with (OUT/'grid.jsonl').open('w') as stream:
        for x, y in grid():
            print(json.dumps([x, y, [t for _, t in forward(x, y, 10)]]), file=stream)
