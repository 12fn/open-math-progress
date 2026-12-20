"""Check maximality independently by regrouping the 100 cells into two bands.
Only the raw balanced squares enter the calculation. All arithmetic is exact.
"""
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path


def feasible_counts(squares):
    # d = 5*(column half) + cyclic diagonal, plus 10 in the bottom band.
    index = [10*(i//5)+5*(j//5)+(j-i)%5 for i in range(10) for j in range(10)]
    partitions = [[p for p in range(100) if index[p] == d] for d in range(20)]
    system = []
    for s in squares:
        # A mate meets each of the five translates of s in 25 ones.
        system.append([sum(s[p] for p in block) for block in partitions]+[125])
    for start,end in ((0,10),(10,20)):
        system.append([int(start<=d<end) for d in range(20)]+[25])
    system.append([int(d%10 < 5) for d in range(20)]+[25])
    # Solve for pivot variables over the rationals.
    rows = [[Fraction(z) for z in r] for r in system]
    pivot = {}
    for col in range(20):
        r = next((i for i, row in enumerate(rows) if row[col]), None)
        if r is None:
            continue
        v = rows.pop(r)
        u = [x/v[col] for x in v]
        for w in rows + list(pivot.values()):
            c = w[col]
            w[:] = [b-c*a for a,b in zip(u,w)]
        pivot[col] = u
    free = sorted(set(range(20))-pivot.keys())
    for choice in product(range(6), repeat=len(free)):
        z = [0]*20
        for j, x in zip(free,choice):
            z[j]=x
        for j,row in pivot.items():
            z[j]=row[-1]-sum(row[h]*z[h] for h in free)
        if any(x not in range(6) for x in z):continue
        if any(sum(a*b for a,b in zip(z,row))!=row[-1] for row in system):continue
        # Complementing a mate exchanges z[0] with 5-z[0].
        if z[0]<=2:
            yield tuple(map(int,z))


def band_totals(target, scores):
    # Put the rows down in order, indexing each row by its ten diagonals.
    # Each choice contains all diagonals forced to be one in this row.
    @lru_cache(None)
    def options(must, may):
        mask = may
        out = []
        while True:
            if mask & must == must and mask.bit_count() == 5:
                out.append((mask,tuple(k for k in range(10) if mask>>k&1)))
            if mask==0:break
            mask=(mask-1)&may
        return out

    weight = [[sum(scores[10*r+5*(k//5)+(r+k)%5] for k in range(10) if m>>k&1)
               for m in range(1024)] for r in range(5)]
    left = list(target)
    def rec(r, subtotal):
        if r==5:
            yield subtotal
            return
        forced = sum(1<<j for j in range(10) if left[j]==5-r)
        usable = sum(1<<j for j in range(10) if left[j]>0)
        for mask, ones in options(forced,usable):
            for j in ones:left[j]-=1
            yield from rec(r+1,subtotal+weight[r][mask])
            for j in ones:left[j]+=1
    yield from rec(0,0)


def verify(data,k):
    if len(data)!=101*k or k<1:
        raise ValueError("file size")
    squares=set()
    for i in range(k):
        row = data[101*i:101*(i+1)]
        if row[-1]!=10 or set(row[:-1])!={48,49}:raise ValueError("format")
        s = tuple(c-48 for c in row[:-1])
        if any(sum(s[r::10])!=5 or sum(s[10*r:10*r+10])!=5 for r in range(10)):
            raise ValueError("balance")
        if any(sum(a*b for a,b in zip(s,t))!=25 for t in squares):
            raise ValueError("orthogonality")
        squares.add(s)
    for s in squares:
        translated = tuple(s[10*(5*(i//5)+(i+1)%5)+5*(j//5)+(j+1)%5]
                           for i in range(10) for j in range(10))
        if translated not in squares: raise ValueError("requires shift closure")
    # Base 64 encodes all ten column counts and k intersection sizes.
    tests = [tuple(int(p%10==c) for p in range(100)) for c in range(10)] + sorted(squares)
    weights = [sum(t[p] << (6*i) for i,t in enumerate(tests)) for p in range(100)]
    goal = sum(value << (6*i) for i,value in enumerate([5]*10+[25]*k))
    for z in sorted(feasible_counts(squares), key=lambda t: -t.count(0)-t.count(5)):
        print("testing",z,flush=True)
        top = set(band_totals(z[:10],weights[:50]))
        if any(goal-x in top for x in band_totals(z[10:],weights[50:])):
            raise ValueError("a mate exists")
    print(f'PASS maximal {k}-MOFS(10)')


if __name__=="__main__":
    verify(Path(sys.argv[1]).read_bytes(),int(sys.argv[2]))
