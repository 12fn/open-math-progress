import sys
from field import add, mul, dot
from itertools import product
# Grassl [32,4,26] construction, low coefficients first; None means 0
polys=[
 [None,0,2,5], [0,0,6,6], [0,5,2,3], [0,1,5,3],
 [0,0,None,0], [0,7,0,0], [None,0,5,0], [0,2,7,5]]
powers=[1]
for j in range(7): powers.append(mul(5,powers[-1]))
base=[[0 if a is None else powers[a] for a in p] for p in polys]
cols=[p[-k:]+p[:-k] for k in range(4) for p in base][:30]
with open(sys.argv[1],'w') as f:
    for row in zip(*cols): print(''.join(map(str,row)),file=f)
for n in (29,30):
    print(n,min(sum(dot(v,p)!=0 for p in cols[:n]) for v in product(range(9),repeat=4) if any(v)))
