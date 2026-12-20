import sys; sys.path.insert(0,'.')
from yaudit import *
c=candidates(); print("area-admissible",len(c))
surv=[(w,W) for w,W in c if reid_ok(Lcells(W,w),(W*W-(W-w)**2)//6)]
print("after Reid",len(surv))
# also confirm w odd never survives area, and parity reasoning
print("odd w in c:", [x for x in c if x[0]%2][:5])
import collections
byw=collections.Counter(w for w,W in surv); print(sorted(byw.items()))
open('candidates.txt','w').write("\n".join(f"{w} {W} {(W*W-(W-w)**2)//6}" for w,W in surv)+"\n")
# verify panel
L=open('../panel.txt').read().split('\n')
W,w=map(int,L[0].split()); tiles=[list(map(int,l.split())) for l in L[1:] if l.strip()]
cells=Lcells(W,w); used=set(); ORS=set(OR)
for t in tiles:
    pts=[(t[i],t[i+1]) for i in range(0,12,2)]
    mx=min(p[0] for p in pts); my=min(p[1] for p in pts)
    assert tuple(sorted((x-mx,y-my) for x,y in pts)) in ORS, t
    for p in pts:
        assert p in cells and p not in used, p
        used.add(p)
assert used==cells
print("panel OK", W, w, len(tiles), len(cells))
# is panel diag-symmetric board: yes by construction. check nondegenerate
