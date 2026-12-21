"""Verify every cell of certificates/rows.tsv without importing distances.py.

Use the unshortened cycle recurrence (15), plain monomial quotients (9),
and an independent packing search on counts with no group-size cutoff.
This program checks the stored outputs, not just their marginals.
"""
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
from time import monotonic


def read():
    lines = Path("certificates/rows.tsv").read_text().splitlines()
    if lines[0].split() != ["n","k","h","counts_for_d_0_through_n_minus_1"]:
        raise ValueError("header")
    tables = {}
    for line in lines[1:]:
        n,k,h,*row = map(int,line.split())
        mat = tables.setdefault((n,k),[])
        if h != len(mat)+1 or len(row) != n or min(row) < 0:
            raise ValueError((n,k,h))
        mat.append(row)
    return tables


def coefficients(n):
    """[u^h] lambda_n using the original geometric sums, no prefixes."""
    rho = (1,1,-2)
    prev = {(1,0,0):(0,0), (0,1,0):(0,0), (0,0,1):(0,-1)}
    for m in range(2,n+1):
        layer = {}
        for a in range(m+1):
            for b in range(m-a+1):
                e = a,b,m-a-b
                out = [0]*(m+1)
                for i,power in enumerate(e):
                    if power == 0:
                        continue
                    f = list(e)
                    f[i] -= 1
                    scale = power*(rho[i]+(2//rho[i])*(power-1))
                    for h,v in enumerate(prev[tuple(f)]):
                        out[h] += scale*v
                        out[h+1] += power*v
                    for l in range(i+1,3):
                        mult = 2*(rho[l]*power-rho[i]*e[l])
                        if not mult:
                            continue
                        indices = f.copy()
                        terms = []
                        for _ in range(power):
                            terms.append(prev[tuple(indices)])
                            indices[i] -= 1
                            indices[l] += 1
                        for h,col in enumerate(zip(*terms)):
                            out[h] += mult*sum(col)
                layer[e] = tuple(out)
        prev = layer
    return prev


def aggregate(n,q):
    """Forward transpose of the Lean recursion. Only c is implicit.

    Encode a,b in the two lowest positions. Higher positions store the
    counts of residues 1 to q-1, or the total cycle count for modulus 1.
    """
    radix = n+1
    layers = [{0:1}]
    for m in range(1,n+1):
        poly = {}
        for j in range(m,0,-1):
            choices = comb(m-1,j-1)*factorial(j-1)*2**(j-1)
            r = j % q
            shift = radix**2 if q == 1 else (radix**(r+1) if r else 0)
            by = j*radix
            for key, coef in layers[m-j].items():
                s = key + shift
                t = choices*coef
                poly[s+j] = poly.get(s+j,0) + t
                poly[s+by] = poly.get(s+by,0) + t
                poly[s] = poly.get(s,0) - 2*t
        layers.append(poly)
    return layers[-1]


def score_function(q):
    # Zero residues cannot form a group by themselves unless q=1.
    # Pick one occurrence, discard it or try every containing submultiset.
    @lru_cache(None)
    def optimum(p):
        if q == 1:
            return p[0]
        if not any(p):
            return 0
        i = next(i for i,x in enumerate(p) if x)
        rest = list(p)
        rest[i] -= 1
        best = optimum(tuple(rest))
        for g in product(*(range(x+1) for x in rest)):
            if (i + sum(r*x for r,x in enumerate(g,1))) % q == 0:
                left = tuple(x-y for x,y in zip(rest,g))
                best = max(best, 1 + optimum(left))
        return best
    return optimum


def verify(n,k,weights,mat):
    q = k-1
    score = score_function(q)
    numerators = [[0]*n for _ in range(n)]
    columns = {}
    for index,v in aggregate(n,q).items():
        if not v:
            continue
        rest,a = divmod(index,n+1)
        key,b = divmod(rest,n+1)
        if key not in columns:
            digits = []
            x = key
            for _ in range(max(q-1,1)):
                x,digit = divmod(x,n+1)
                digits.append(digit)
            if x:
                raise ArithmeticError("overflow")
            columns[key] = -((score(tuple(digits))-n)//q)
        d = columns[key]
        if d < 0 or d >= n:
            raise ArithmeticError("invalid distance")
        row = numerators[d]
        for h,w in enumerate(weights[a,b,n-a-b][1:]):
            row[h] += v*w
    score.cache_clear()
    denom = 2*factorial(n)*(2**(n-1)*factorial(n-1))
    if len(mat) != n or sum(map(sum,mat)) != prod(range(1,2*n,2)):
        raise ValueError((n,k,"total"))
    for h in range(n):
        for d in range(n):
            if numerators[d][h] != mat[h][d]*denom:
                raise ValueError((n,k,h+1,d))


def main():
    start = monotonic()
    tables = read()
    cells = 0
    for n in (8,12,16,20,32,64):
        w = coefficients(n)
        for k in range(2,{32:7,64:5}.get(n,n+2)):
            verify(n,k,w,tables.pop((n,k)))
            cells += n*n
            print(f"PASS n={n}, k={k}, elapsed {monotonic()-start:.1f}s",flush=True)
    if tables:
        raise ValueError("unexpected rows")
    print(f"PASS all {cells} distance cells by whole-cycle aggregation")


if __name__ == "__main__":
    main()
