"""The 'if' side of Theorem 33 for small n, exact test: full family and hub family."""
import sys,itertools; sys.argv=['x','none']
from exact import Fam
for n in (4,5,6):
    A=[(c[0],)+p for m in range(2,n+1) for c in itertools.combinations(range(n),m) for p in itertools.permutations(c[1:])]
    H=[c for c in A if 0 in c]
    # objects up to symmetry: any one for full; hub and one other for hub
    if n<6: print(n,'full, failure:',bool(Fam(n,A).fail(1)),flush=True)
    f=Fam(n,H); print(n,'hub, failure:',bool(f.fail(0)),bool(f.fail(1)),flush=True)
