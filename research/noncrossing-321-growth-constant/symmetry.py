"""Test the parity involutions on the fixed points of reverse-complement."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from brute import brute

def reflect(w):
    return tuple(n-1-x for x in reversed(w))

def pair(w):
    m=n//2
    if n%2==0:
        return tuple(n-1-x if x in (m-1,m) else x for x in w)
    a=w.index(m)
    b=len(w)-1-a
    if b==a+1:
        return None
    mid=w[a+1:b]
    low=iter(sorted(set(x for x in mid if x<m)))
    high=iter(sorted(set(x for x in mid if x>m)))
    sub={}
    for x in mid:
        if x not in sub:
            sub[x]=next(high if x<m else low)
    return w[:a+1]+tuple(sub[x] for x in mid)+w[b:]

if not __debug__: raise RuntimeError('assertions required')
for n in range(1,7):
    found=set()
    brute(n,found)
    fixed={w for w in found if reflect(w)==w}
    left=set()
    for w in fixed:
        v=pair(w)
        if v is None:
            left.add(w[:n-1])
        else:
            assert v in fixed and v!=w and pair(v)==w
    keep=len(left)
    if n%2:
        found=set()
        brute(n//2,found)
        assert found==left
    print(n,len(fixed),keep)
