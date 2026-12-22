"""Direct signed-volume test of bounded translates, compared with the exact theorem."""
from itertools import combinations,product
from math import gcd
from fractions import Fraction as F

def diff(p,q):
    return tuple(x-y for x,y in zip(p,q))
def cross(p,q):
    x,y,z=p
    a,b,c=q
    return (y*c-z*b,z*a-x*c,x*b-y*a)
def dot(p,q):
    return sum(x*y for x,y in zip(p,q))

def content(u,gens):
    """Largest m with u in m H, where H is the integer span of gens. Row reduction over Z."""
    rows=[list(g) for g in gens]
    u=list(u); coeffs=[]
    for c in range(len(u)):
        while sum(r[c]!=0 for r in rows)>1:
            a=min((r for r in rows if r[c]),key=lambda r:abs(r[c]))
            rows=[r if r is a else [x-(r[c]//a[c])*y for x,y in zip(r,a)] for r in rows]
        pivot=next((r for r in rows if r[c]),None)
        if pivot is None:
            assert u[c]==0
            continue
        q,rest=divmod(u[c],pivot[c])
        assert rest==0
        coeffs.append(q)
        u=[x-q*y for x,y in zip(u,pivot)]
        rows=[r for r in rows if r is not pivot]
    assert not any(u)
    return gcd(*coeffs)

def test(points):
    n=len(points)
    dirs=[diff(points[(i+1)%n],points[i]) for i in range(n)]
    pairs=[]
    for i,j in combinations(range(n),2):
        if j-i in (1,n-1): continue
        c=cross(dirs[i],dirs[j])
        offset=diff(points[j],points[i])
        if any(c):
            u=abs(dot(c,offset))
            g=gcd(*(dot(c,d) for d in dirs))
            assert u and g and u%g==0 and u//g==content((u,),[(dot(c,d),) for d in dirs])
            pairs.append((i,j,u//g))
        else:
            u=cross(dirs[i],offset)
            assert any(u)
            pairs.append((i,j,content(u,[cross(dirs[i],d) for d in dirs])))
    expect={F(m,d) for i,j,m in pairs for d in range(1,m)}
    # Independent finite comparison. Generate sums of up to five translations.
    sums={(0,0,0)}
    for _ in range(5):
        sums|={tuple(x+s*y for x,y in zip(p,d)) for p,d,s in product(sums,dirs,[-1,1])}
    for k in expect|{F(a,b) for b in range(1,5) for a in range(b+1,8*b)}:
        found=False
        for i,j,_ in pairs:
            u=diff(points[j],points[i])
            c=cross(dirs[i],dirs[j])
            for v in sums:
                delta=tuple(x*k.denominator+y*k.numerator for x,y in zip(u,v))
                if (dot(c,delta)==0 if any(c) else not any(cross(dirs[i],delta))):
                    found=True
                    break
            if found: break
        assert found==(k in expect),(points,k)
    print('contents', [m for i,j,m in pairs], 'bad scales', list(map(str,sorted(expect))))
    return expect

if not __debug__: raise SystemExit('Enable assertions')
assert test([(0,0,0),(1,0,0),(1,0,2),(1,1,2),(0,2,1)])=={F(3,2),2,3}
assert not test([(0,0,0),(1,0,0),(1,1,0),(0,1,1)])
# The pentagon of the last section of PROOF.md.
assert test([(0,0,0),(0,2,1),(0,0,2),(1,0,0),(1,1,0)])=={F(4,3),2,4}
# H1 and H2 from pp. 262-263, including parallel pairs.
assert not test([(0,0,1),(1,0,1),(1,0,0),(1,1,0),(0,1,0),(0,1,1)])
assert not test([(0,0,0),(0,1,0),(0,1,1),(0,0,1),(1,0,1),(1,0,0)])
# A hexagon whose parallel pair (edges 0 and 2) has content 2.
P=[(0,0,0),(0,1,2),(2,0,0),(2,1,2),(0,2,1),(1,1,0)]
assert max(test(P))==6
