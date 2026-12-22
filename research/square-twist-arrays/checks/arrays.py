"""Unfolded mirror mesh and proposed orders. All indices run from 0."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import accumulate
from exact import Arrangement, add, sub, rot, det


def quad(points):
    pts=sorted(set(points))
    assert len(pts)==4
    def half(seq):
        h=[]
        for p in seq:
            while len(h)>1 and det(h[-2],h[-1],p)<=0:
                h.pop()
            h.append(p)
        return h[:-1]
    out=half(pts)+half(reversed(pts))
    assert len(out)==4
    return out


def mirror(dx,dy,k=1,margins=(2,2,2,2)):
    # dx,dy are pitches in the original sheet, margins left,right,bottom,top.
    xs,ys=[list(accumulate(map(F,p),initial=F(0))) for p in (dx,dy)]
    n,m=len(xs),len(ys)
    a,b=(F(k)+1)/2,(1-F(k))/2
    l,r,t,u=map(F,margins)
    assert k>0 and min(margins)>a and all(d>2*a for d in [*dx,*dy])
    boundary=((-l,xs[-1]+r),(-t,ys[-1]+u))
    pts=defaultdict(list)
    long,short,bevel={},{},defaultdict(list)
    for i,x in enumerate(xs):
        for j,y in enumerate(ys):
            # At E the two outgoing rays are east and north. Rotate both
            # rays and the corner together, then reflect on odd sites.
            p,v=(a,b),(1,0)
            def orient(p):
                return (-p[0],p[1]) if (i+j)%2 else p
            def edge(v):
                dx,dy=orient(v)
                return ('H' if dx else 'V',i-int(dx<0),j-int(dy<0))
            for _ in range(4):
                dx,dy=orient(add(v,rot(v)))
                q=('Q',i-int(dx<0),j-int(dy<0))
                d=('D',i,j)
                pt=add((x,y),orient(p))
                for f in (q,d,edge(v),edge(rot(v))):
                    pts[f].append(pt)
                for side,h in ((short,edge(v)),(long,edge(rot(v)))):
                    assert side.setdefault(h,q)==q
                bevel[edge(v)].append(d)
                p,v=rot(p),rot(v)
    for (kind,i,j),points in list(pts.items()):
        for ax,idx,size in ((0,i,n),(1,j,m)):
            if kind in ('Q','HV'[ax]) and idx in (-1,size-1):
                end=boundary[ax][idx!=-1]
                points.extend([(end,y) if ax==0 else (x,end) for x,y in points])
    faces={f:quad(p) for f,p in pts.items()}

    def label(q,p):
        assert q in (long[p],short[p],*bevel[p])
        return p,1 if q==long[p] else -1
    arr=Arrangement(faces,('D',0,0),label)

    def order(active,signs):
        if len(active)==1:
            return list(active)
        incoming={short[e] for e in signs}
        roots={long[e] for e in signs}-incoming
        assert len(roots)==1,(active,signs,roots)
        root,=roots
        def group(q):
            stack=[q]
            for e,sgn in sorted(signs.items()):
                if long[e]!=q:
                    continue
                if short[e] in active:
                    inner=group(short[e])
                else:
                    d,=set(bevel[e])&active
                    inner=[d]
                if sgn>0:
                    stack=stack+[e]+inner
                else:
                    stack=inner+[e]+stack
            return stack
        return [f for f in group(root) if f in active]
    return arr,order
