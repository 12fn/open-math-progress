"""Offline verification, Python 3.9+. No search code, packages or floating point."""
import json
import re
import sys
from fractions import Fraction as Q
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Q, row))
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j not in basis:
                basis[j] = [x / v[j] for x in v]
                break
            v = [x - v[j] * b for x, b in zip(v, basis[j])]
    return len(basis)


def sylvester(matrix):
    # Schur complements over Q. Product of the first k pivots = leading k-minor.
    product = Q(1)
    minors = []
    while matrix:
        pivot = Q(matrix[0][0])
        require(pivot > 0, f'nonpositive pivot {len(minors)+1}')
        product *= pivot
        require(product.denominator == 1, 'nonintegral minor')
        minors.append(int(product))
        matrix = [[a - row[0]*b/pivot for a, b in zip(row[1:], matrix[0][1:])]
                  for row in matrix[1:]]
    return minors


def check(data):
    n, m, w, hop, scale = 16, 16, 8, 4, 100000
    require(2*hop <= w <= n//2 and 4*hop <= m <= n, 'parameters')
    x, u = data['x'], data['upper']
    I = range(n)
    require(len(x) == n and len(u) == n*(n+1)//2 and
            all(type(a) is int for a in x+u), 'format')
    require(all(x) and sum(a*a for a in x) < 400, 'center')
    require(any(u), 'zero perturbation')
    def index(i, j):
        i, j = min(i,j), max(i,j)
        return len(u) - (n-i)*(n-i+1)//2 + j-i
    h = [[u[index(i,j)] for j in I] for i in I]
    require(h[1][1] != 0, 'initial block')
    R = (n+w-2)//hop + 1
    sections = [[i for i in I if 0 <= r*hop-i < w] for r in range(R)]
    require(sections == [list(range(a,b+1)) for a,b in
                         [(0,0),(0,4),(1,8),(5,12),(9,15),(13,15)]], 'sections')
    require(all(sum(i in s for s in sections) == 2 for i in I), 'coverage')
    rows = []
    for r,s in enumerate(sections):
        coeff = {}
        for i in s:
            for j in s:
                row = coeff.setdefault(j-i, [0]*len(u))
                row[index(i,j)] += 1
        for d,row in coeff.items():
            require(sum(a*b for a,b in zip(row,u)) == 0, f'section {r}, lag {d}')
            if d >= 0:
                rows.append(row)
    trace = [0]*len(u)
    for i in I:
        trace[index(i,i)] = 1
    rows.append(trace)
    require(sum(h[i][i] for i in I) == 0, 'trace')
    require(len(rows) == 33 and rank(rows) == 31, 'equation count or rank')
    moment = sum(i*h[i][i] for i in I)
    require(moment == -527363, "diagonal moment")
    print("scaled diagonal first moment", moment)
    rad = Q(1,10000)
    require(rad < 1 and (40+rad)*rad < Q(500,scale) == Q(1,200), 'radius')
    minors = sylvester([[scale*x[i]*x[j]+h[i][j]-500*(i==j) for j in I] for i in I])
    print('33 rows, rank 31, all signed lags zero, trace zero, coverage two')
    print('squared center norm', sum(a*a for a in x), 'scaled H[1,1]', h[1][1])
    print('positive leading minors', *minors, sep='\n')
    print('PASS, margin > 1/200, radius 1/10000')


def check_printed(data, text):
    # The numbers printed in proof.md, section 2, are the ones checked above.
    part = text.split('## 2. Exact data', 1)[1]
    signal = re.search(r'x=\(([-\d,]+)\)\^T', part)
    table = re.search(r'```\n([-\d \n]+)\n```', part)
    require(signal and table, 'printed data not found')
    require([int(a) for a in signal[1].split(',')] == data['x'], 'printed signal')
    rows = [[int(a) for a in line.split()] for line in table[1].split('\n')]
    require([len(r) for r in rows] == list(range(16, 0, -1)), 'printed table shape')
    require(sum(rows, []) == data['upper'], 'printed table')
    print('PASS, proof.md prints the same numbers')


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    data = json.loads(path.read_text())
    check(data)
    if len(sys.argv) == 1:
        check_printed(data, (Path(__file__).parent.parent/'proof.md').read_text())
