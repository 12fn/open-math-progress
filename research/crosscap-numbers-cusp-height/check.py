"""Verify the cusp certificates. SnapPy rebuilds each knot exterior from its PD code.
The numerical part uses only Arb/Acb enclosures and integers."""
import json
from pathlib import Path
from flint import ctx, acb, arb, acb_mat
import snappy
ctx.prec=352
ROOT=Path(__file__).resolve().parent
def need(ok,msg):
    if not ok:raise ValueError(msg)
def exact(x):
    return type(x)==int or type(x)==list and all(map(exact,x))
def replay(pd,d):
    need(all(map(exact,d.values())),'integer data')
    snappy.set_rand_seed(d['seed'])
    link=snappy.Link(pd)
    need(link.is_planar() and link.PD_code()==[tuple(x-1 for x in t) for t in pd],'PD replay')
    M=link.exterior()
    if d['canon']: M.canonize()
    need(M.num_cusps()==1 and M.is_orientable(),'exterior')
    g=[[[j,list(p)] for j,p in zip(nbr,perms)]
       for nbr,perms in M._get_tetrahedra_gluing_data()]
    need(g==d['faces'],'marked triangulation')
    c,r=M._get_cusp_indices_and_peripheral_curve_data()
    for i,row in enumerate(g):
        for f,(j,p) in enumerate(row):
            need(sorted(p)==list(V) and (i,f)!=(j,p[f]),'face')
            need(sum(p[a]>p[b] for b in V for a in range(b))%2,'orientation')
            k,q=g[j][p[f]]
            need(k==i and all(q[p[a]]==a for a in V),'paired')
            for z in [0,2]:
                for v in V:
                    w=r[4*i+z][4*v+f]
                    need((not w if v==f else w==-r[4*j+z][4*p[v]+p[f]]) and
                         not r[4*i+z+1][4*v+f] and
                         sum(r[4*i+z][4*v:4*v+4])==0,'peripheral chain')
    return r

V=range(4)
def edge_classes(g):
    left={(i,a,b) for i in range(len(g)) for a in V for b in V if a!=b}
    while left:
        e=[min(left)]
        left.remove(e[0])
        for i,a,b in e:
            for f in set(V)-{a,b}:
                j,p=g[i][f]
                t=(j,p[a],p[b])
                if t in left:left.remove(t);e.append(t)
        for i,a,b in e:left.remove((i,b,a))
        yield e

# Sparse automatic differentiation: value at the centre, value on the box, derivative on the box.
class Jet:
    def __init__(s,c,v,d):
        s.c,s.v,s.d=c,v,d
    def __neg__(s):
        return Jet(-s.c,-s.v,{i:-a for i,a in s.d.items()})
    def __add__(s,t):
        return Jet(s.c+t.c,s.v+t.v,
                   {i:s.d.get(i,0)+t.d.get(i,0) for i in s.d.keys()|t.d.keys()})
    def __sub__(s,t):return s+(-t)
    def __mul__(s,t):
        return Jet(s.c*t.c,s.v*t.v,
                   {i:s.d.get(i,0)*t.v+t.d.get(i,0)*s.v for i in s.d.keys()|t.d.keys()})
    def inv(s):
        need(not s.v.contains(0),'denominator')
        u=1/s.v
        return Jet(1/s.c,u,{i:-a*u*u for i,a in s.d.items()})
    def __truediv__(s,t):return s*t.inv()
zero=Jet(acb(0),acb(0),{})
one=Jet(acb(1),acb(1),{})
rad=arb(2)**-166
unit=arb(0,rad)

def root(eq):
    n=len(eq)
    J=acb_mat([[e.d.get(j,0) for j in range(n)] for e in eq])
    b=J.mid().inv().mid()
    F=b*acb_mat([[e.c] for e in eq])
    D=b*J
    for i in range(n):
        err=sum(abs(D[i,j]-int(i==j)) for j in range(n))
        need(abs(F[i,0])+rad*err<rad,'root inclusion')

def det(a,b):return (a.conjugate()*b).imag
def check(pd,d,fine=None):
    r=replay(pd,d)
    g=d['faces'];n=len(g)
    edges=list(edge_classes(g))
    need(n==len(edges)==len(d['centers'])>0,'edge count')
    shapes=[]
    for i,(x,y) in enumerate(d['centers']):
        c=(acb(x,y)/10**64).mid()
        z=Jet(c,c+acb(unit,unit),{i:acb(1)})
        need(z.v.imag>0,'positive tetrahedron')
        shapes.append([z,(one-z).inv(),one-z.inv()])
    def param(i,a,b):return shapes[i][(a^b)-1]
    eq=[]
    for e in edges[:-1]:
        prod=one
        for i,a,b in e:prod=prod*param(i,a,b)
        eq.append(prod-one)
    def triangle(i,v):
        a,b,c=sorted(set(V)-{v})
        if v%2:b,c=c,b
        return {a:zero,b:one,c:param(i,v,a)}
    T={(0,0):triangle(0,0)}
    queue=[(0,0)]
    periods=[acb(0),acb(0)]
    for i,v in queue:
        X=T[i,v]
        for f in V:
            if v==f:continue
            j,p=g[i][f]
            dst=(j,p[v])
            a,b=sorted(set(V)-{v,f})
            if dst not in T:
                Y=triangle(*dst)
                t=(X[b]-X[a])/(Y[p[b]]-Y[p[a]])
                T[dst]={k:X[a]+t*(z-Y[p[a]]) for k,z in Y.items()}
                queue.append(dst)
            Y=T[dst]
            delta=X[a].v-Y[p[a]].v
            if [i,v,f]==d['loop']:
                eq.append((X[b]-X[a])-(Y[p[b]]-Y[p[a]]))
                need(abs(delta)>0,'nonconstant translation')
            if (i,v,f)<(j,p[v],p[f]):
                for k in (0,1):
                    periods[k]+=r[4*i+2*k][4*v+f]*delta
    need(len(T)==4*n and len(eq)==n,'torus and loop')
    root(eq)
    m,l=periods
    A=abs(det(m,l))
    h=arb(d['level'])/10**10
    need(h>0 and abs(m)>0 and A>0,'scale')
    twice=arb(0)
    U=arb(d['hi'])/10**6
    if fine is not None:
        # Tighter test for a specified interval of maximal heights.
        L,U=fine
        need(0<L<U,'fine endpoints')
        h=A/(abs(m)*L)
    collision=False
    for (i,v),tri in T.items():
        a,b,c=[z.v for z in tri.values()]
        D=det(b-a,c-a)
        need(D>0,'triangle')
        twice+=D
        if not abs((a-b)*(b-c)*(c-a))<2*D*h:
            sides=[abs(a-b),abs(b-c),abs(c-a)]
            need(any(x<2*h and x*x>y*y+z*z for x,y,z in
                     (sides,sides[1:]+sides[:1],sides[2:]+sides[:2])),'opposite')
        for w in tri:
            j=min(set(V)-{v,w})
            u=T[i,w]
            B=abs((tri[j].v-tri[w].v)*(u[j].v-u[v].v))
            need(B<h*h,'overlap')
            collision |= A*A<U*U*abs(m)**2*B
    need(A<twice,'index')
    if fine is not None:
        need(collision,'fine upper')
        return True
    need(0<d['lo']<d['hi'] and A*10**6>d['lo']*abs(m)*h,'low')
    need(collision,'high')
    return d['lo'],d['hi']
from functools import cache
import tarfile
@cache
def packed():
    files={}
    for part in sorted((ROOT/'geometry').glob('*.tar.xz')):
        with tarfile.open(part) as t:
            for i in t:
                need(i.isfile() and i.name not in files,'archive')
                files[i.name]=t.extractfile(i).read()
    return files
def read(name):
    f=ROOT/'geometry'/(name+'.json')
    return json.loads(f.read_bytes() if f.exists() else packed()[f.name])
if __name__=='__main__':
    from check_upper import ALL,rank,verify,witness
    from database_knotinfo import link_list
    rows={r['name']:r for r in link_list()[1:]}
    for name in ALL:
        p=json.loads(rows[name]['pd_notation'])
        w=verify(name,p,witness(name))
        lo,hi=check(p,read(name))
        b=rank(name)
        need(lo>6000000*(b-2),'threshold')
        print(name,w,lo,hi,'C =',b,flush=True)
