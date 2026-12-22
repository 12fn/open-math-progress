"""Independently verify every optimum, using integers throughout. Read solver output on stdin."""
from fractions import Fraction
from itertools import combinations, permutations
import sys

if not __debug__:
    raise SystemExit('Run without -O so that all checks execute.')


def check(line, s, mode, edges, triples):
    word, ratio, *nums = line.split()
    assert tuple(map(int, word)) == s and ratio == mode
    scale, value, *rest = map(int, nums)
    e = len(edges)
    assert scale > 0 and len(rest) >= e and (len(rest)-e) % 2 == 0
    x = rest[:e]
    assert all(t >= 0 for t in x)
    assert all(x[t] <= x[a]+x[b] for t, a, b in triples)
    # Direct pair tests, no inverse permutation or loop over crossed slots.
    K, T = [], []
    for i, j in edges:
        u, v = s[i-1], s[j-1]
        K.append(int(u > v))
        T.append(int(min(i,u) <= v <= max(i,u)) + int(min(j,v) <= u <= max(j,v)))
    num, den = (K,T) if ratio == 'K/T' else (T,K)
    assert sum(a*b for a,b in zip(x, den)) == (scale if any(K) else 0)
    assert sum(a*b for a,b in zip(x, num)) == value
    # Dual prices y are also scaled. The denominator row is last.
    # Check A^T y >= scale*num, y >= 0, b^T y == value.
    y = [0]*(1+len(triples))
    for index,price in zip(rest[e::2],rest[e+1::2]):
        assert 0 <= index < len(y) and y[index] == 0 and price > 0
        y[index] = price
    assert y[-1] == value
    total = [value*b for b in den]
    for price,(t,a,b) in zip(y, triples):
        total[t] += price
        total[a] -= price
        total[b] -= price
    assert all(lhs >= scale*rhs for lhs,rhs in zip(total,num))
    return Fraction(value, scale)


def main():
    lines = iter(sys.stdin)
    count = 0
    print("n   permutations    sup K/T (count)    sup T/K (count)")
    for n in range(1,8):
        vertices = range(1,n+1)
        edges = list(combinations(vertices,2))
        idx = {frozenset(pair):t for t,pair in enumerate(edges)}
        triples = [(t,idx[frozenset((i,k))],idx[frozenset((j,k))]) for t,(i,j) in enumerate(edges)
                   for k in vertices if k not in (i,j)]
        assert len(triples) == n*(n-1)*(n-2)//2
        results = {'K/T':[], 'T/K':[]}
        for s in permutations(vertices):
            for mode, values in results.items():
                opt = check(next(lines), s, mode, edges, triples)
                count += 1
                if s != tuple(vertices):
                    values.append(opt)
                else:
                    assert opt == 0
        def summary(vals):
            if not vals:
                return 'undefined'
            top = max(vals)
            return f'{top} ({vals.count(top)})'
        print(f"{n} {1+len(results['K/T']):10} {summary(results['K/T']):>18} {summary(results['T/K']):>18}")
    assert next(lines,None) is None
    print(f"{count} exact primal/dual certificates verified, including identity LPs.")


if __name__ == '__main__':
    main()
