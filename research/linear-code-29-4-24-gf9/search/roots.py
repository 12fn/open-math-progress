from field import *
from itertools import combinations,permutations
from collections import Counter
# dual coordinates
frame=[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]
def arc(h):
    return all(dot(cross(a,b),c) for a,b,c in combinations(h,3))
def transform(a,b,c,d):
    rows=[cross(x,y) for x,y in [(b,c),(c,a),(a,b)]]
    return [[mul(x,inv(dot(r,d))) for x in r] for r in rows]
def normalized(h):
    a,b,c,d,*t=h
    g=transform(a,b,c,d)
    return tuple(sorted(normal([dot(r,x) for r in g]) for x in t))
def maps(h):
    for t in permutations(h):
        yield normalized(t)
def concurrent():
    # x=(X,Y,Z). empty X=0, Y=0, X+Y=0, Z=0, aX+bY+Z=0. a=1 or (a,b)=(0,1).
    for a,b in [(1,b) for b in range(9)]+[(0,1)]:
        yield frame[:3]+[(1,1,0),normal((a,b,1))]
def roots():
    yield from concurrent()
    rest=[x for x in pts if arc(frame+[x])]
    seen=set()
    for x,y in combinations(rest,2):
        if (x,y) not in seen and arc(frame+[x,y]):
            h=frame+[x,y]
            seen.update(maps(h))
            yield h
if __name__=='__main__':
    for i,h in enumerate(roots()):
        print(i, h, len(set(pts).difference(*(line[v] for v in h))),flush=True)
