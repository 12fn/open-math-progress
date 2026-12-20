#!/usr/bin/env python3
"""Check an upper bound on every binary mark. No optimizer or external modules."""
from pathlib import Path
from collections import Counter
import re
import sys

UPPER = {13: 58, 14: 66, 15: 75, 17: 95, 19: 116}
ROOT = Path(__file__).resolve().parent / 'certificates'


def require(ok, why):
    if not ok:
        raise ValueError(why)


def number(s):
    require(re.fullmatch(r'-?[0-9]+\.[0-9]{14}', s), 'expected fixed point')
    return int(s.replace('.', ''))


def check_pd(A):
    # Exact integer elimination with a rigorous downward correction.
    # Only the lower triangle is needed after testing symmetry.
    m = len(A)
    require(all(A[i][j] == A[j][i] for i in range(m) for j in range(i)), 'asymmetry')
    for k in range(m):
        p = A[k][k]
        require(p > 0, f'nonpositive pivot {k}')
        for i in range(k+1, m):
            row = A[i]
            t = row[k]
            if t:
                for j in range(k+1, i+1):
                    row[j] -= (t * A[j][k]) // p
            row[i] -= m-k-1


def verify(n, path):
    N = n*n
    L, B, cuts = {}, {}, []
    U = None
    for line in path.read_text(encoding='ascii').splitlines():
        kind, *args = line.split()
        if kind == 'C':
            w = number(args[0])
            v = list(map(int, args[1:]))
            require(w >= 0 and len(v) % 2 == 1 and
                    all(1 <= abs(i) <= N+1 for i in v), 'invalid odd square')
            cuts.append((w, v))
        else:
            r, s, w = args
            a, b = int(r), int(s)
            z = number(w)
            if kind == 'U':
                require(U is None and a == b == 0, 'duplicate or malformed U')
                U = z
            elif kind == 'L':
                require(0 <= b <= a < n and a > 0 and z >= 0 and
                        (a,b) not in L, 'invalid shift weight')
                L[a,b] = z
            else:
                require(kind == 'B' and 0 <= b <= a <= (n-1)//2 and
                        (a,b) not in B, 'invalid diagonal')
                B[a,b] = z
    total = sum(L.values())
    require(total > 0 and U is not None and U < total * (UPPER[n]+1), 'threshold')
    # Matrix on [2*R_i - 1 for i in grid] ++ [1]. Coefficient unit 1/(32*10^14).
    H = [[0]*(N+1) for _ in range(N+1)]
    H[N][N] = 32*U - 16*N*total
    cells = [divmod(i, n) for i in range(N)]
    for i,(r,c) in enumerate(cells):
        boundary = tuple(sorted((min(r,n-1-r), min(c,n-1-c)), reverse=True))
        z = 32*B.get(boundary, 0)
        H[i][i] += z
        H[N][N] -= z
        H[i][N] -= 8*total
        H[N][i] -= 8*total
        for j,(u,v) in enumerate(cells):
            a,b = sorted((abs(u-r),abs(v-c)), reverse=True)
            # Four signed shifts on an axis or diagonal, eight otherwise.
            z = (2 if b == 0 or a == b else 1)*L.get((a,b), 0)
            H[i][j] += z
            H[N][j] += z
            H[i][N] += z
            H[N][N] += z

    def rotate(i):
        if i == N:
            return N
        r,c = cells[i]
        return n*c+(n-1-r)

    for w, v in cuts:
        H[N][N] += 32*w
        for mirror in [False, True]:
            f = Counter()
            for k in v:
                i = abs(k)-1
                if mirror and i != N:
                    i = (i//n)*n + n-1-i%n
                f[i] += 1 if k > 0 else -1
            for _ in range(4):
                for i, a in f.items():
                    for j, b in f.items():
                        H[i][j] -= 4*w*a*b
                f = {rotate(i):v for i,v in f.items()}
    check_pd(H)
    if n in (13,17):
        cost = L[1,0]
        budget = 2*(U-UPPER[n]*total)
        cap = {13:0,17:1}[n]
        require(0 <= budget < (cap+1)*cost, 'axial restriction')
        print(f'n={n}: twice slack {budget}, unit orbit coefficient {cost}, total axial excess <= {cap}')
    print(f'n={n}: PD, {len(cuts)} odd squares, Q <= {U}/{total}, hence Q <= {UPPER[n]}')


if __name__ == '__main__':
    if len(sys.argv) == 3:
        verify(int(sys.argv[1]), Path(sys.argv[2]))
    else:
        require(len(sys.argv) == 1, 'usage: verify_bound.py [n path]')
        for n in UPPER:
            verify(n, ROOT / f'{n}.bound')
