"""Standalone check, no imports of mesh, search or arrangement code."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import defaultdict

if not __debug__:
    raise RuntimeError('Do not disable assertions')

# Coordinates are those of the *folded* sheet. Give each pleat its own
# bit and list turns as (face-up, face-down, sign factor, endpoints).
def polygons(s):
    A=('Q',0,-1)
    B=('Q',0,0)
    H=('H',0,0)
    poly={A:[(-1,-1),(s+1,-1),(s+1,0),(-1,0)],
          B:[(0,-1),(s,-1),(s,1),(0,1)],
          H:[(-1,0),(0,-1),(s,-1),(s+1,0)]}
    folds=[(A,H,1,(-1,0),(s+1,0)),(B,H,-1,(0,-1),(s,-1))]
    for i in (0,1):
        j=2*i-1
        d=('D',i,0)
        north,south,outer=('V',i,0),('V',i,-1),('H',j,0)
        high,low=('Q',j,0),('Q',j,-1)
        def xy(x,y):
            return (s-x,y) if i else (x,y)
        for f,pts in [
            (d,[(1,0),(0,1),(-1,0),(0,-1)]),
            (north,[(0,-1),(1,0),(1,1),(0,1)]),
            (south,[(0,1),(-1,0),(-1,-1),(0,-1)]),
            (outer,[(1,0),(0,1),(-1,1),(-1,0)]),
            (high,[(-1,0),(1,0),(1,1),(-1,1)]),
            (low,[(-1,-1),(0,-1),(0,1),(-1,1)])]:
            poly[f]=[xy(*p) for p in pts][::1-2*i]
        for f,g,b,p,q in [
            (d,H,-1,(-1,0),(0,-1)),
            (B,north,1,(0,-1),(0,1)),(high,north,-1,(1,0),(1,1)),
            (d,north,-1,(0,-1),(1,0)),
            (low,south,1,(0,1),(0,-1)),(A,south,-1,(-1,0),(-1,-1)),
            (d,south,-1,(0,1),(-1,0)),
            (high,outer,1,(-1,0),(1,0)),(low,outer,-1,(-1,1),(0,1)),
            (d,outer,-1,(1,0),(0,1))]:
            folds.append((f,g,b,xy(*p),xy(*q)))
    return poly,folds


def edges(ps):
    return zip(ps,ps[1:]+ps[:1])


def samples():
    # Each support has equation ax+by=c+ds for affine c+ds. Enumerate
    # parallel coincidences and incidences with nonparallel intersections.
    def lines(s):
        for poly in polygons(s)[0].values():
            for (x,y),(u,v) in edges(poly):
                a,b=v-y,x-u
                scale=a or b
                yield F(a,scale),F(b,scale),F(a*x+b*y,scale)
    lineset=set()
    for (a,b,r),(aa,bb,t) in zip(lines(F(1,3)),lines(F(2,3)),strict=True):
        assert (a,b)==(aa,bb)
        lineset.add((a,b,2*r-t,3*(t-r)))
    critical={F(0),F(1)}
    def insert(c,d):
        if d and 0<-c/d<1:
            critical.add(-c/d)
    for (a,b,c,d),(e,f,g,h) in combinations(lineset,2):
        det=a*f-b*e
        if not det:
            assert (a,b)==(e,f)
            insert(c-g,d-h)
            continue
        for u,v,w,z in lineset:
            insert(u*(c*f-b*g)+v*(a*g-c*e)-w*det,
                   u*(d*f-b*h)+v*(a*h-d*e)-z*det)
    pts=sorted(critical)
    return sorted(critical-{0,1}|{(a+b)/2 for a,b in zip(pts,pts[1:])})


def cross(a,b,p):
    return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])


def test(s,certs):
    poly,turns=polygons(s)
    # Scale by twice the denominator. Quarter each grid square by its
    # diagonals. All mesh segments are unions of triangle edges.
    n=2*s.denominator
    def pt(p):
        assert all((v*n)%1==0 for v in p)
        return tuple(2*int(v*n) for v in p)
    poly={f:list(map(pt,ps)) for f,ps in poly.items()}
    around=defaultdict(list)
    cells=set()
    for i in range(-n,int((s+1)*n)):
        for j in range(-n,n):
            x,y=2*i,2*j
            for p,q in edges([(x,y),(x+2,y),(x+2,y+2),(x,y+2)]):
                tri=[p,q,(x+1,y+1)]
                c=tuple(sum(v) for v in zip(*tri))
                cell=frozenset(f for f,ps in poly.items() if all(
                    cross(a,b,(c[0]-2*a[0],c[1]-2*a[1]))>0 for a,b in edges(ps)))
                cells.add(cell)
                for u,v in edges(tri):
                    around[tuple(sorted((u,v)))].append(cell)
    pairs=sorted({p for cell in cells for p in combinations(sorted(cell),2)})
    bits=sorted({g for f,g,b,u,v in turns})
    checks=set()
    for (u,v),incident in around.items():
        if len(incident)<2:
            incident.append(frozenset())
        assert len(incident)==2
        through=incident[0]&incident[1]
        folds=[]
        for f,g,_,a,b in turns:
            a,b=sorted((pt(a),pt(b)))
            if a<=u<v<=b and cross(a,b,u)==cross(a,b,v)==0:
                assert sum({f,g}<=c for c in incident)==1
                folds.append((f,g))
        for cell in incident:
            local=tuple(p for p in folds if p[0] in cell)
            if local:
                checks.add((local,through))
    for word,raw in certs.items():
        signs=dict(zip(bits,word,strict=True))
        t=dict(zip(pairs,raw,strict=True))
        assert set(raw)<={'0','1'}
        def lt(f,g):
            return t[f,g]=='1' if f<g else t[g,f]=='0'
        for f,g,b,_,_ in turns:
            assert lt(f,g)==(signs[g]*b==1)
        for cell in cells:
            # A tournament is a total order iff its win counts are 0..n-1.
            assert sorted(sum(lt(f,g) for g in cell if g!=f) for f in cell)==list(range(len(cell)))
        for folds,through in checks:
            for f,g in folds:
                assert all(lt(f,h)==lt(g,h) for h in through)
            for (f,g),(h,j) in combinations(folds,2):
                assert (lt(f,h)==lt(g,h))==(lt(f,j)==lt(g,j))
    return len(pairs)


def check_strip():
    with open('strip.txt') as src:
        certs={tuple(1 if x=='+' else -1 for x in w):v
               for w,v in (line.split() for line in src)}
    expected={(w,h,e,l,u,r,v) for w,h,e,l,u,r,v in product((-1,1),repeat=7)
              if u!=v and (l if h==u else r)!=h}
    assert set(certs)==expected and len(certs)==32
    for s in samples():
        size=test(s,certs)
        print('strip',s,'checked',len(certs),'certificates of',size,'comparisons')


if __name__=='__main__':
    check_strip()
