"""Generate the 32 assignments with face-order certificates at pitch 5/2."""
from itertools import product
from fractions import Fraction as F
from arrays import mirror

a,_=mirror([F(5,2)],[])
for bits in product((-1,1),repeat=7):
    w=a.witness(dict(zip(a.bits,bits)))
    if w is not None:
        print(''.join('+' if b==1 else '-' for b in bits),
              ''.join(str(int(w[p])) for p in sorted(w)))
