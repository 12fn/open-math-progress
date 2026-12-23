# Lemma 15 check: M={0,1,2} full, r=3, some legal cycle on {0,1,2,3} through 3, not all; every arc at 3 has a witness (excursions = single agents)
from w1 import *
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
f=RI(4,core)
three=[i+1 for i,q in enumerate(f.cy) if 3 in q]
for i,q in enumerate(f.cy):
    if 3 not in q: f.add([i+1])
f.add(three); f.add([-v for v in three]); fs=[]
while True:
    r=f.ok()
    if r is None: break
    F=set(r); fs.append(frozenset(F)); f.add([-(i+1) if q in F else i+1 for i,q in enumerate(f.cy)])
print('core families',len(fs)); left=[len(fs)]
for e in [(1,3),(3,1),(0,3),(3,0),(2,3),(3,2)]:
    P=[Pat(c) for c in patterns(e) if max(c)>3]
    fs=[F for F in fs if any(any(q[i-1]==e[0] and q[i]==e[1] for i in range(len(q))) for q in F) or any(p.ok(F) for p in P)]
    print(e,len(fs),flush=True); left.append(len(fs))
assert left==[54,33,23,11,7,1,0],left      # no family is left
