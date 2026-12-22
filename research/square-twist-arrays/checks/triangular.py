"""Hexagon twists in a triangular tiling, coordinates in (1,i sqrt(3))."""
from collections import defaultdict
from fractions import Fraction as F
from exact import Arrangement,add,sub,mul,det,edges,key
from arrays import quad
from uniform import stack


def triangular(length,run,width=1):
    # Triangle side length. Pleat shift along a triangle side is -run,
    # normal distance sqrt(3)*width. The three vertices of one up triangle
    # supply complete D hexagons. Retain all incident P and their Q faces.
    l=F(length)
    def pos(i,j):
        return (l*(i+F(j,2)),l*F(j,2))
    def move(z):
        # c/L*(sin theta - i cos theta), L=length/sqrt(3)
        x,y=z
        return ((3*width*x+3*run*y)/l,(3*width*y-run*x)/l)
    seed={(0,0),(1,0),(0,1)}
    by_edge=defaultdict(dict)
    hexagons=defaultdict(set)
    faces={}
    for i in range(-1,2):
        for j in range(-1,2):
            for orient in (0,1):
                p1,p2=(i+1,j),(i,j+1)
                tri=[(i,j),p1,p2] if not orient else [(i+1,j+1),p2,p1]
                if seed.isdisjoint(tri):
                    continue
                q=('Q',i,j,orient)
                origin=mul(F(1,3),tuple(map(sum,zip(*(pos(*p) for p in tri)))))
                corners={p:add(pos(*p),move(origin)) for p in tri}
                faces[q]=list(corners.values())
                for v,w in edges(tri):
                    hexagons[v].add(corners[v])
                    if v in seed or w in seed:
                        by_edge[key(v,w)][v]=q,corners[v],corners[w]
    for v in seed:
        pts=hexagons[v]
        assert len(pts)==6
        poly=[min(pts)]
        for _ in range(5):
            cur=poly[-1]
            poly.append(next(q for q in pts if q!=cur and all(
                det(cur,q,r)>=0 for r in pts)))
        faces['D',*v]=poly
    groups={}
    for (v,w),ends in by_edge.items():
        q,x,y=ends[v]
        t,z,r=ends[w]
        e=('P',v,w)
        faces[e]=quad([x,y,z,r])
        groups[e]=({q,('D',*v)},{t,('D',*w)})
    def label(q,e):
        a,b=groups[e]
        assert q in a|b
        return e,1 if q in a else -1
    arrangement=Arrangement(faces,('D',0,0),label,metric=3)
    def order(active,signs):
        return stack(active,signs,groups.__getitem__)
    # Force a directed triangle on the three D's when testing failure.
    cycle=set(edges([(0,0),(1,0),(0,1)]))
    signs={e:-1 if (e[2],e[1]) in cycle else 1 for e in groups}
    return arrangement,order,signs
