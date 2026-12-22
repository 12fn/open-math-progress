"""Exact check of the hop-two example in every-hop.md (N = 9, L = 2, W = 4).

The signal and the matrix are read from every-hop.md itself.  Python 3 standard library.
"""
import re
from pathlib import Path

from exact_examples import positive_definite, sections, unpack

N, L, W = 9, 2, 4
text = (Path(__file__).resolve().parent.parent/'every-hop.md').read_text()
part = text.split('**N = 9 fails.**', 1)[1]
x = [int(a) for a in re.search(r'x=\(([-\d,]+)\)', part)[1].split(',')]
rows = [[int(a) for a in r.split()] for r in re.search(r'```\n([-\d \n]+)\n```', part)[1].split('\n')]
assert len(x) == N and [len(r) for r in rows] == list(range(N, 0, -1))
K = unpack(N, sum(rows, []))
K = [[K[min(i, j)][max(i, j)] for j in range(N)] for i in range(N)]

S = sections(N, L, W)
assert S == [[0], [0, 1, 2], [1, 2, 3, 4], [3, 4, 5, 6], [5, 6, 7, 8], [7, 8]]


def lag_sums_vanish(K):
    return all(sum(K[i][i + d] for i in s if i + d in s) == 0 for s in S for d in range(W))


def dominated(K):                                  # 10(xx* - 0.7 I) + K > 0, where H = K/10
    return positive_definite([[10*x[i]*x[j] + K[i][j] - 7*(i == j) for j in range(N)] for i in range(N)])


assert 0 not in x and any(any(r) for r in K)
assert lag_sums_vanish(K) and dominated(K)
assert 100*sum(a*a for a in x) < 224**2            # |x| < 22.4
assert 2*224*65 + 10 < 7*65**2                     # 2*22.4/65 + 1/65^2 < 0.7
damaged = [r[:] for r in K]
damaged[0][1] += 1
damaged[1][0] += 1
assert not lag_sums_vanish(damaged)
print('PASS, hop two: the example with N = 9 and every signal within 1/65 of it')
