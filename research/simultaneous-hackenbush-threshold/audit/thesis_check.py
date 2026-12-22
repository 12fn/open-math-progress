from ref import *
from itertools import product
print("stalks: Conj 7.1.11 on paths, and Theorem 7.1.13 cordon scores")
def stalk(cs):
    t=()
    for c in reversed(cs): t=((c,t),)
    return t
bad=0;n=0
for L in range(1,11):
    for cs in product((1,-1),repeat=L):
        t=stalk(cs); g=game(t); n+=1
        assert g[0] in (-1,0,1)
        if val(t)>Q(2,3) and not g[3]: bad+=1
        if Q(0)<val(t)<Q(2,3) and g[0]!=0: print("low win",cs,val(t),g[0])
print(n,"stalks; value>2/3 without forced win:",bad)
bad=[];n=0
for h in range(1,5):
    for leaves in product((0,1,-1),repeat=h-1):   # one leaf at most at each interior vertex
        t=()
        for i in range(h,0,-1):
            here=list(t)
            if i<h and leaves[i-1]: here.append((leaves[i-1],()))
            t=((1,tuple(sorted(here))),)
        a=leaves.count(1);b=leaves.count(-1);g=game(t); n+=1
        if g[1]!=h+a-b: bad.append((h,leaves,g[1],h+a-b))
print(n,"cordons; mismatches with n+a-b:",len(bad),bad[:3])
