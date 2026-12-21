"""Independent rebuild of the 19-vertex tree from the prose description, exhaustive fibers.
Model: p_u -> prod_{edges (parent->child)} t_{u(parent) u(child)}, order 00,01,10,11.
Optional 'root' model: extra row = indicator of root label (pi_{u(root)} factor), 5 rows."""
import sys
from collections import defaultdict
from itertools import combinations_with_replacement as cwr

# build: root r has children (v1, leaf); v1 has children (leaf, P); P perfect of height 3
children = {}
nxt = [0]
def new():
    v = nxt[0]; nxt[0] += 1; children[v] = []; return v
def perfect(h):
    v = new()
    if h > 0:
        children[v] = [perfect(h-1), perfect(h-1)]
    return v
r = new(); v1 = new(); l0 = new(); children[r] = [v1, l0]
l1 = new(); P = perfect(3); children[v1] = [l1, P]
N = nxt[0]
edges = [(p, c) for p in children for c in children[p]]
assert N == 19 and len(edges) == 18 and all(len(children[v]) in (0, 2) for v in children)

def col(w, root_row):
    a = [0]*4
    for p, c in edges:
        a[2*((w >> p) & 1) + ((w >> c) & 1)] += 1
    return tuple(([(w >> r) & 1] if root_row else []) + a)

def run(root_row):
    mult = defaultdict(int)
    for w in range(1 << N):
        mult[col(w, root_row)] += 1
    cols = sorted(mult)
    print('model', 'root-row' if root_row else 'Eriksson eq(1) no root', 'labelings', sum(mult.values()), 'distinct cols', len(cols))
    return cols, mult

def add(*c): return tuple(map(sum, zip(*c)))

cols, mult = run(False)
A = (14, 0, 1, 3); B = (6, 0, 3, 9); Z = (18, 0, 0, 0)
assert A in mult and B in mult and Z in mult
print('mult A,B,Z (labelings per column):', mult[A], mult[B], mult[Z])
assert add(A, A, A) == add(B, Z, Z)
for j in (1, 2, 3, 4):
    tgt = tuple(j*x for x in A)
    poss = [c for c in cols if all(x <= y for x, y in zip(c, tgt))]
    fib = [m for m in cwr(poss, j) if add(*m) == tgt]
    print(f'fiber of A^{j}: {len(fib)} monomials')
    for m in fib: print('   ', m)
    if j == 3:
        others_with_A = [m for m in fib if A in m and m != (A, A, A)]
        print('   other monomials containing X_A:', others_with_A)

# root-parameter variant: is X_A^3 - X_B X_Z^2 even in the ideal?
cols5, mult5 = run(True)
A5 = [c for c in cols5 if c[1:] == A]; B5 = [c for c in cols5 if c[1:] == B]; Z5 = [c for c in cols5 if c[1:] == Z]
print('root-model lifts of A,B,Z:', A5, B5, Z5)
