"""Translate the plain integer certificate to source literals for Lean."""
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
rows = [list(map(int,s.split())) for s in (here.parent/'cert/H.txt').read_text().splitlines()]
assert len(rows) == 256 and all(len(row) == 128 for row in rows)
assert all(0 <= x < 10**11 for row in rows for x in row)
# Build the two branches and close each triangle.
a = [[] for _ in range(128)]
for child in range(1,128):
    p = 0 if child in (1,2,65) else child-1
    a[child].append(p)
    a[p].append(child)
for u in [62,125]:
    a[u].append(u+2)
    a[u+2].append(u)

def tree(xs, i=0):
    if len(xs)==1: return xs[0]
    k=len(xs)//2
    return '(if i.val < %d then %s\n  else %s)'%(i+k,tree(xs[:k],i),tree(xs[k:],i+k))

def pack(row):
    return str(sum(x*10**(11*j) for j,x in enumerate(row)))

with open(Path(sys.argv[1]) if len(sys.argv)>1 else here/'Data.lean','w') as f:
    print('import Verify\nnamespace Moran', file=f)
    print('def neighbors (i : Site) : List Site :=\n ',tree(list(map(str,a))),file=f)
    for i in range(2):
        print('def block%d (i : Site) : Nat :=\n '%i,tree([pack(row) for row in rows[i*128:i*128+128]]),file=f)
    print('''def data : Input := ⟨neighbors, fun b i j =>
  (if b then block0 i else block1 i) / (10^(11*j.val)) % 100000000000⟩
end Moran''',file=f)
