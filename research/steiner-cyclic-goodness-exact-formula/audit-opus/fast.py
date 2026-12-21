# O(v) key-count check of the proof.md tables (uses build() from build.py), large orders.
import sys
from build import build, U_of
def check(v):
    ordr,col,coset=build(v); H=(v-1)//2; U=U_of(v)
    cnt={}
    def add(k): cnt[k]=cnt.get(k,0)+1
    mingood=v
    def row(x,y):
        assert 1<=x<=H and 1<=y<=H, (v,x,y)
        z=x+y if x+y<=H else v-x-y
        return z
    for x,y in ordr:
        z=row(x,y)
        for d in (x,y,z):
            for i in range(3): add((d,i))
        mingood=min(mingood,v-max(x,y,v-x-y))
    for x,y,i in col:
        z=row(x,y)
        add((x,i%3)); add((y,(i+x)%3))
        add((z,i%3) if x+y<=H else (z,(i+x+y)%3))
        mingood=min(mingood,v-max(x,y,v-x-y))
    if coset:
        q=v//3
        for i in range(3): add((q,i))
        mingood=min(mingood,v-q)
    if v%3==0 or True:
        pass
    want={(d,i) for d in range(1,H+1) for i in range(3)}
    # for 3 !| v, colors are only bookkeeping; ordinary rows give all 3 anyway
    assert set(cnt)==want and all(c==1 for c in cnt.values()), (v,[k for k in want if cnt.get(k,0)!=1][:5])
    return mingood, U
lo,hi=int(sys.argv[1]),int(sys.argv[2]); n=0
for v in range(max(lo,37),hi+1):
    if v%6 in (1,3):
        g,U=check(v); n+=1
        assert g==U,(v,g,U)
print('ok',n,'orders through',hi)
