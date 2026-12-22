# negative controls + single-vertex local count
from mirror import *
from itertools import product
import random
m=Mirror([0,3],[0,3],(2,)*4);sg={e:random.randint(0,1) for e in m.pl};lt=m.verify(sg);bad=0
for p in m.pairs:
    q=dict(lt);q[p]=not q[p]
    try:
        m.checkpairs(q)
        ok=True
        for S in m.cells:
            if sorted(sum(q[(a,b)] if a<b else not q[(b,a)] for a in S if a!=b) for b in S)!=list(range(len(S))): ok=False
        for e in m.pl:
            for x,y in m.forced(e,sg[e]):
                if not (q[(x,y)] if x<y else not q[(y,x)]): ok=False
    except AssertionError: ok=False
    bad+=not ok
print('single-comparison flips rejected',bad,'of',len(m.pairs))
# single vertex E=(1,0) alone, 4 rays cut by a small box
F1=F(1,2);v=(F(1),F(0));B=[(F1,-F1),(3*F1,-F1),(3*F1,F1),(F1,F1)]
segs=[(v,(3*F1,F(0))),(v,(F(1),F1)),(v,(F1,F1)),(v,(F1,-F1))]+[(B[i],B[(i+1)%4]) for i in range(4)]
w=Fold(trace(segs));S=w.solver();print('one vertex: valid MV',sum(S.solve([w.mv(f,g,x) for (f,g),x in zip(w.creases,W)]) for W in product((0,1),repeat=4)),'of 16')
# all-MV local count for the 1x2 array: enumerate MV satisfying each vertex constraint, then fold test at pitch 4 & 3
