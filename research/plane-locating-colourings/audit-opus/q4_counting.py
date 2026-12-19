"""Own recomputation of the order-4, k=5 exclusion numbers in proof.md section 5."""
import itertools
from math import comb
from counting import f
q, k, n = 4, 5, 21
F = {x: f(q, x) for x in range(0, 9)}
print('f(4,1..8) =', [F[x] for x in range(1, 9)])
def W(d, x):
    sizes = sorted([r for r in range(d+1) for _ in range(comb(d, r))], reverse=True)
    return sum(sizes[:x])
# mixed case: 5 classes per side, sizes 1..8, sum 21
best = None; mins = set()
for c in itertools.combinations_with_replacement(range(1, 9), 5):
    if sum(c) != n: continue
    s = sum(F[x] for x in c)
    if best is None or s < best: best, mins = s, {c}
    elif s == best: mins.add(c)
print('D_5(21) =', best, 'minimisers', sorted(mins))
allc = sorted(sorted([r for r in range(k) for _ in range(comb(k-1, r))], reverse=True)*k, reverse=True)
print('upper total =', sum(allc[:2*n]), ' 2*D =', 2*best, ' subsets of size>=2 on 4 symbols:', sum(comb(4, r) for r in range(2, 5)))
# one point-only colour + four mixed
m1 = min(F[x0]-W(4, x0) + sum(F[x]-W(3, x) for x in xs)
         for x0 in range(1, 9) for xs in itertools.product(range(1, 5), repeat=4) if x0+sum(xs) == n)
m2 = min(sum(F[y]-W(4, y) for y in ys) for ys in itertools.product(range(1, 9), repeat=4) if sum(ys) == n)
print('min1 =', m1, ' min2 =', m2, ' sum =', m1+m2, '(>0 excludes)')
print('f-W4 on 1..8:', [F[x]-W(4, x) for x in range(1, 9)], ' f-W3 on 1..4:', [F[x]-W(3, x) for x in range(1, 5)])
print('two point-only: (k+s)2^(k-s-2) =', (k+2)*2**(k-4), ' one each capacity =', 8+3*4)
