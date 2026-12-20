#!/usr/bin/env python3
"""Second check, in ordinary 0/1 coordinates. Uses no code from either solver
or the other verifiers. Inputs in the checked-in certificate directory.
"""
import math
import re
from fractions import Fraction
from pathlib import Path
from itertools import product

root = Path(__file__).resolve().parent
src = root / 'certificates'


def test(condition):
    if not condition:
        raise ValueError('independent check failed')


def score(n, path, expected):
    grid = path.read_text().splitlines()
    test(len(grid) == n and all(len(row) == n and set(row) <= set('10') for row in grid))
    lean = (root / 'lean' / 'Marks.lean').read_text()
    literal = lean.split(f'def m{n} : List Nat :=')[1].split(']')[0].split('[')[1]
    test([r.strip() for r in literal.split(',')] == ['0b'+row for row in grid])
    rows = [int(row,2) for row in grid]
    p = sum(r.bit_count() for r in rows)
    side = []
    offsets = []
    for x,y in product(range(1-n,n),repeat=2):
        if x or y:
            offsets.append((x,-y))  # increasing bit number moves left
            side.append(sum(((rows[r]<<max(y,0)) & (rows[r+x]<<max(-y,0))).bit_count()
                            for r in range(n) if 0 <= r+x < n))
    for i in range(n):
        for j in range(n):
            test(grid[i][j] == grid[j][i])
    s = max(side)
    test((p,s,p-s,side.count(s)) == expected)
    if n != 7:
        section = (root/'MARKS.md').read_text().split(f'## Order {n}\n')[1].split('## Order')[0]
        pictures = [line.split('│')[1] for line in section.splitlines() if '│' in line]
        test(pictures == [''.join('██' if v=='1' else '  ' for v in row) for row in grid])
        directions = {tuple(map(int,z)) for z in re.findall(r'\((\d+), (-?\d+)\)',section)}
        test(directions == {z for z,v in zip(offsets,side) if z>(0,0) and v==s})
        start = p-s
        for line in section.split('Distance   Counts')[1].strip().splitlines():
            d,*counts = map(int,line.split())
            test(start == d and counts == [side.count(p-d-i) for i in range(len(counts))])
            start += len(counts)
        test(start == p+1)
    print(n, 'grid OK', expected)


def positive(A):
    # Construct an approximate integer Cholesky factor of 2^100*A - delta*I.
    # Test the exact residual of 2^100*A for strict positive diagonal dominance.
    n = len(A)
    delta = 1 << 110
    rows = []
    allowance = [0]*n
    for i in range(n):
        v = []
        for j,w in enumerate(rows):
            test(A[i][j] == A[j][i])
            d = (A[i][j]<<100) - sum(x*y for x,y in zip(v,w))
            q,r = divmod(d,w[-1])
            v.append(q)
            allowance[i] += r
            allowance[j] += r
        d = (A[i][i]<<100) - sum(x*x for x in v)
        test(d > delta)
        v.append(math.isqrt(d-delta))
        rows.append(v)
    test(max(allowance) < delta)


def upper(n,path,limit):
    # Homogeneous variables (1, R_1, ..., R_{n^2}) in row-major order.
    N = n*n
    A = [[0]*(N+1) for _ in range(N+1)]
    def at(r,c):
        return r*n+c+1

    def read(v):
        q = Fraction(v)*10**14
        test(q.denominator == 1)
        return q.numerator

    weight = axis = 0
    bound = None
    for line in path.read_text().splitlines():
        op, *values = line.split()
        if op == 'C':
            t = read(values[0])
            indices = list(map(int,values[1:]))
            test(t >= 0 and len(indices)%2 == 1)
            for tr,h,v in product([0,1],repeat=3):
                linear = {0:0}
                for x in indices:
                    test(1 <= abs(x) <= N+1)
                    sign = -1 if x < 0 else 1
                    if abs(x) == N+1:
                        linear[0] += sign
                    else:
                        i,j = divmod(abs(x)-1,n)
                        if tr:
                            i,j = j,i
                        k = at(n-1-i if h else i,n-1-j if v else j)
                        linear[k] = linear.get(k,0) + 2*sign
                        linear[0] -= sign
                A[0][0] += t
                for i,u in linear.items():
                    for j,w in linear.items():
                        A[i][j] -= t*u*w
            continue
        a,b = map(int,values[:2])
        t = read(values[2])
        if op == 'U':
            test(bound is None)
            bound = t
            A[0][0] += 8*t
        elif op == 'B':
            for r,c in product(range(n),repeat=2):
                x,y = min(r,n-1-r), min(c,n-1-c)
                if (x,y)==(a,b) or (y,x)==(a,b):
                    k = at(r,c)
                    A[k][k] += 32*t
                    A[k][0] -= 16*t
                    A[0][k] -= 16*t
        else:
            test(op == 'L' and t >= 0 and 0 <= b <= a < n and a > 0)
            weight += t
            if (a,b)==(1,0):
                axis += t
            # Representatives modulo simultaneous negation.
            directions = {(d,e*s) for d,e in [(a,b),(b,a)] for s in [-1,1]
                          if d > 0 or e*s > 0}
            test(len(directions) in (2,4))
            for dr,dc in directions:
                for i in range(n-dr):
                    for j in range(max(0,-dc),min(n,n-dc)):
                        k,l = at(i,j),at(i+dr,j+dc)
                        A[k][l] += 4//len(directions)*t
                        A[l][k] += 4//len(directions)*t
    for k in range(1,N+1):
        A[k][0] -= 4*weight
        A[0][k] -= 4*weight
    test(weight > 0 and bound < (limit+1)*weight)
    positive(A)
    if n in (13,17):
        first_excluded = 1 if n == 13 else 2
        test(Fraction(bound,weight) < limit + Fraction(axis*first_excluded, 2*weight))
    print(n, 'unrestricted upper OK',limit)


def mixing(n, limit, path=None):
    # Sum over all signed permutations of each shift, using bit shifts.
    result = {}
    for line in (path or src / f'{n}.mix').read_text().splitlines():
        w, g = line.split()
        test(int(w)>0 and len(g)==n*n and set(g) <= set('01'))
        rows = [int(g[i:i+n],2) for i in range(0,n*n,n)]
        p = sum(v.bit_count() for v in rows)
        for x in range(1,n):
            for y in range(x+1):
                total = 0
                for r,c in [(x,y),(y,x)]:
                    for i in range(n-r):
                        a,b = rows[i],rows[i+r]
                        total += ((a<<c)&b).bit_count() + ((b<<c)&a).bit_count()
                result[x,y] = result.get((x,y),0) + int(w)*(4*(p-limit)-total)
    test(min(result.values())>0)
    print(n, 'mixture OK')


if __name__ == '__main__':
    mixing(13,58)
    mixing(17,95)
    score(7,src/'ex52.grid',(30,14,16,4))
    for n,counts,u in [(13,(100,43,57,2),58),(14,(118,52,66,16),66),
                       (15,(132,57,75,20),75),(17,(172,78,94,8),95),
                       (19,(211,95,116,28),116)]:
        score(n,src/f'{n}.grid',counts)
        upper(n,src/f'{n}.bound',u)
