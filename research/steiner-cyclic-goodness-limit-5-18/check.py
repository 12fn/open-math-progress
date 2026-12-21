"""Independent finite tests on the generated systems, including direct windows."""
from itertools import combinations
from design import starters,blocks

if not __debug__:
    raise RuntimeError("Run without -O")

def direct(v,k):
    pairs=set()
    for row in blocks(v):
        assert len(set(row))==3
        for p in combinations(sorted(row),2):
            assert p not in pairs
            pairs.add(p)
        # A containing window can always be started at the first of
        # its three points without losing the other two.
        assert not any(all((i-s)%v<k for i in row) for s in row)
    assert len(pairs)==v*(v-1)//2
    if v<100:
        B={frozenset(row) for row in blocks(v)}
        for s in range(v):
            win=[(s+i)%v for i in range(k)]
            assert all(frozenset(b) not in B for b in combinations(win,3))

def check(v):
    k,orbits=starters(v)
    t,r=divmod(v,18)
    assert k==5*t+{1:0,3:1,7:3,9:1+t%2,13:3+t%2,15:3}[r]
    assert (5*v+19)//18-2<=k<=(5*v+19)//18
    freq=[0]*v
    for length,row in orbits:
        assert len(set(row))==3 and all(0<=i<v for i in row)
        assert length==v or (length==v//3 and row==(0,length,2*length) and 3*length==v)
        for i in row:
            for j in row:
                if i!=j:freq[(i-j)%v]+=length
        assert min(max((j-i)%v for j in row) for i in row)>=k
    assert freq==[0]+[v]*(v-1)
    if v<=250:direct(v,k)

if __name__=='__main__':
    for v in range(37,3600):
        if v%6 in (1,3):check(v)
    print("Passed all 1188 admissible orders 37..3597. Explicit development through 249.")
