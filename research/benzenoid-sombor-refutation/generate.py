"""Produce row certificates and a compressed table of optimal interior deficits."""
import json
from math import isqrt
from itertools import groupby
from pathlib import Path

def box(s):
    a,b,c = [(s+j)//3 for j in range(3)]
    p=(a+b-c-1)//2
    return [(x,y) for x in range(a) for y in range(b) if p<=x+y<p+c]

def cut(points, depths):
    # trim by sums of slacks of consecutive supporting inequalities
    def forms(x,y):
        return x,x+y,y,-x,-x-y,-y
    hi=list(map(max,zip(*(forms(*p) for p in points))))
    def keep(pt):
        gaps=[a-b for a,b in zip(hi,forms(*pt))]
        return all(gaps[i-1]+gaps[i]>=t for i,t in enumerate(depths))
    return [p for p in points if keep(p)]

def rows(points):
    result=[]
    for x,g in groupby(sorted(points),key=lambda p:p[0]):
        ys=[y for _,y in g]
        assert ys==list(range(min(ys),max(ys)+1))
        result.append([x,min(ys),max(ys)])
    return result

cap=lambda s:(s*s+3)//12
bays=lambda D:isqrt(12*D+9)-3
span=lambda h:isqrt(12*h-4)+1
out=Path('certificates')
patches={}
for h in range(2,25):
    s=span(h)
    pts=box(s)
    D=len(pts)-h
    if D: # delete extreme corners with three neighbours
        for j in range(D):
            for x,y in (pts if j==0 else pts[::-1]):
                if sum((x+i,y+k) in pts for i,k in [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)])==3:
                    pts.remove((x,y))
                    break
    patches[str(h)]=rows(pts)
patches["7905"]=rows(box(308))
patches["first"]=rows(cut(box(309),[4,4,4,4,3,3]))
patches["10981"]=rows([(x-60,y-60) for x,y in box(363)])
plus=[(x,y) for x in range(-60,62) for y in range(-60,61) if abs(x+y)<=60]
patches["extended"]=rows(cut(plus,[4]*6))
(out/'patches.json').write_text(json.dumps(patches,indent=None)+'\n')

def winner(h):
    s=span(h)
    return max(range(s//220+1), key=lambda d:bays(cap(s+d)-h)-(11+2*26**0.5)*d)
with (out/'levels.txt').open('w') as f:
    a=2
    for d,group in groupby(map(winner,range(2,cap(1600)+1))):
        b=a+len(list(group))-1
        print(a,b,d,file=f)
        a=b+1
