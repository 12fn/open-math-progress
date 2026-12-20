#!/usr/bin/env python3
"""Independent brute-force recomputation of the row weights used in the certificates (no closed formulas).
even k: count lattice cells of the L1 ball of radius r centred (0,y) with row <= c-1.
k=3:    area of the open L1 diamond of radius 2 centred (0,y) below the line y'=c, by counting the area-1/4 triangles
        of the triangulation x,y,x+y,x-y in Z (each triangle is inside or outside; tested at its centroid, exact fractions)."""
from fractions import Fraction as F
import sys
def even(k,R):
    r=k//2; c=R-r
    return [sum(1 for dx in range(-r,r+1) for yy in range(y-r,y+r+1) if abs(dx)+abs(yy-y)<=r and yy<=c-1) for y in range(R)]
def odd3(R):
    r=2; c=R-r; out=[]
    for y in range(R):
        cnt=0
        for X in range(-3,3):
            for Y in range(y-3,y+3):
                # unit square [X,X+1]x[Y,Y+1], 4 triangles with centroids:
                for cx,cy in ((F(1,2),F(1,6)),(F(1,2),F(5,6)),(F(1,6),F(1,2)),(F(5,6),F(1,2))):
                    px,py=X+cx,Y+cy
                    if abs(px)+abs(py-y)<r and py<c: cnt+=1
        a=F(cnt,4); assert a.denominator==1; out.append(int(a))
    return out
ok=True
for fn in sys.argv[1:]:
    h=open(fn).readline().split(); K=int(h[1]); R=int(h[3]); w=[int(x) for x in h[9:]]
    g=even(K,R) if K%2==0 else odd3(R)
    print(fn,"weights",w,"brute force",g,"OK" if g==w else "MISMATCH"); ok&=(g==w)
sys.exit(0 if ok else 1)
