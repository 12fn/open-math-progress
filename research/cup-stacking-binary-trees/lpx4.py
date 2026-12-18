import itertools, numpy as np, sys
from lpx import edges
from lpx3 import mats, CASES, interior
for m in (4,5,6):
  for par in (0,1):
    for d in range(0,2*m):
        E=edges(par,d,m)
        if not E: continue
        A,B=mats(E,m)
        # drop isolated nodes
        rows=[i for i in range(4*m) if A[i].any()]
        rA=np.linalg.matrix_rank(A[rows]); rC=np.linalg.matrix_rank(np.vstack([A[rows],B[:3]]))
        print('m',m,'par',par,'d',d,'edges',len(E),'nodes',len(rows),'/',4*m,'rank A',rA,'rank [A;B]',rC,'(need',len(rows)+3,')')
