"""Checker for 11n_179 and 12n_669. Standard library only: every enclosure is
an interval with unbounded integer endpoints."""
import json
from pathlib import Path

PD = {
 '11n_179': [[6,2,7,1],[3,10,4,11],[14,8,15,7],[11,19,12,18],[22,16,1,15],[16,22,17,21],[17,13,18,12],[8,14,9,13],[5,20,6,21],[9,2,10,3],[19,4,20,5]],
 '12n_669': [[1,7,2,6],[3,8,4,9],[5,11,6,10],[7,16,8,17],[9,19,10,18],[24,12,1,11],[22,14,23,13],[20,16,21,15],[17,3,18,2],[19,4,20,5],[14,22,15,21],[12,24,13,23]]
}

def require(ok, why):
    if not ok:
        raise ValueError(why)

def diagram(name, d):
    p = d['pd']
    require(p == PD[name], "diagram")
    n = len(p)
    mask = d['mask']
    require(0 <= mask < 2**n, "mask size")
    # Darts, in cyclic order around the vertices. Test the planar rotation system.
    ends = {i: [] for i in range(1,2*n+1)}
    for i,x in enumerate(sum(p, [])):
        ends[x].append(i)
    mate = {}
    for i,j in ends.values():
        mate[i],mate[j] = j,i
    def cycles(perm):
        left = set(perm)
        total = 0
        while left:
            i = min(left)
            j = i
            while j in left:
                left.remove(j)
                j = perm[j]
            require(j == i, "permutation")
            total += 1
        return total
    def turn(i,k):
        return 4*(i//4)+(i+k)%4
    require(cycles({i: turn(j,1) for i,j in mate.items()}) == n+2, "sphere")
    require(cycles({i: turn(j,2) for i,j in mate.items()}) == 2, "one component")
    successor = lambda x: x%(2*n)+1
    smooth = {}
    incoherent = False
    # Traversal labels 1,...,2n. Between successive underpasses use one generator.
    under = {}
    for i,(a,b,c,e) in enumerate(p):
        require(c == successor(a) and (successor(b)==e or successor(e)==b), "directions")
        bit = mask >> i & 1
        incoherent |= (b if bit == 0 else e) == (b if successor(b)==e else e)
        for j in range(4):
            smooth[4*i+j] = 4*i+(j ^ (3 if bit else 1))
        under[a] = (b,1 if successor(b)==e else -1)
    circles = cycles({i:smooth[j] for i,j in mate.items()}) // 2
    require(incoherent and n+1-circles == 4, "nonorientable state of rank 4")
    arc = {}
    count = 0
    for x in ends:
        arc[x] = count % n
        if x in under:
            count += 1
    require(count==n, "underpasses")
    return circles, [(arc[b],s) for b,s in under_sorted(under)]

def under_sorted(under):
    return [under[x] for x in sorted(under)]

Q = 10**105
RAD = Q//10**65
class I:
    """[a/Q,b/Q]"""
    def __init__(self,a,b=None):
        self.a, self.b = a, a if b is None else b
        require(self.a <= self.b, "interval")
    def __neg__(s):
        return I(-s.b,-s.a)
    def __add__(s,t):
        return I(s.a+t.a,s.b+t.b)
    def __sub__(s,t):
        return s + (-t)
    def __mul__(s,t):
        a,b,c,d = s.a,s.b,t.a,t.b
        p = a*c,a*d,b*c,b*d
        return I(min(p)//Q,-((-max(p))//Q))
    def recip(s):
        require(s.a>0,"positive denominator")
        return I(Q*Q//s.b,-((-Q*Q)//s.a))
    def mag(s):
        return max(abs(s.a),abs(s.b))
    def mid(s):
        return I((s.a+s.b)//2)

class C:
    """A rectangle in C."""
    def __init__(self,x,y=I(0)):
        self.x,self.y = x,y
    def __neg__(s):
        return C(-s.x,-s.y)
    def __add__(s,t):
        return C(s.x+t.x,s.y+t.y)
    def __sub__(s,t):
        return s + (-t)
    def __mul__(s,t):
        return C(s.x*t.x-s.y*t.y,s.x*t.y+s.y*t.x)
    def norm(s):
        return s.x*s.x+s.y*s.y
    def inv(s):
        u = s.norm().recip()
        return C(s.x*u,-s.y*u)
    def __truediv__(s,t):
        return s*t.inv()
    def mag(s):
        return s.x.mag()+s.y.mag()
    def mid(s):
        return C(s.x.mid(),s.y.mid())

def integer(a):
    return C(I(a*Q))
zero,one = integer(0),integer(1)

class Jet:
    """Function at center, function on box, and sparse complex derivative on box."""
    def __init__(s,c,v,d):
        s.c,s.v,s.d = c,v,d
    def __neg__(s):
        return Jet(-s.c,-s.v,{i:-a for i,a in s.d.items()})
    def __add__(s,t):
        return Jet(s.c+t.c,s.v+t.v,
                   {i:s.d.get(i,zero)+t.d.get(i,zero) for i in s.d.keys()|t.d.keys()})
    def __sub__(s,t):
        return s+(-t)
    def __mul__(s,t):
        return Jet(s.c*t.c,s.v*t.v,
                   {i:s.d.get(i,zero)*t.v+t.d.get(i,zero)*s.v for i in s.d.keys()|t.d.keys()})
    def inv(s):
        u = s.v.inv()
        return Jet(s.c.inv(),u,{i:-a*u*u for i,a in s.d.items()})
    def __truediv__(s,t):
        return s*t.inv()
J0,J1 = Jet(zero,zero,{}),Jet(one,one,{})

def root(eq):
    # Enclose [B J(box) | B F(center)] by constant elementary row operations.
    n = len(eq)
    M = [[f.d.get(i,zero) for i in range(n)] + [f.c] for f in eq]
    for k in range(n):
        j = max(range(k,n),key=lambda i:M[i][k].mid().mag())
        M[j],M[k] = M[k],M[j]
        pivot = M[k][k].mid().inv()
        M[k] = [pivot*a for a in M[k]]
        for i in range(n):
            if i!=k:
                b = M[i][k].mid()
                M[i] = [x-b*y for x,y in zip(M[i],M[k])]
    for i,r in enumerate(M):
        err = sum((a-integer(int(i==j))).mag() for j,a in enumerate(r[:-1]))
        require(Q*r[-1].mag()+RAD*err < RAD*Q, "root inclusion")

V = range(4)
def parity(p):
    return (-1)**sum(p[i]>p[j] for j in V for i in range(j))

def triangulate(d):
    g = d['faces']
    n = len(g)
    require(n==len(d['centers'])>0 and all(len(row)==4 for row in g),"sizes")
    for i,row in enumerate(g):
        for f,(j,p) in enumerate(row):
            require(j in range(n) and sorted(p)==list(V) and (i,f)!=(j,p[f]),"pairing")
            k,q = g[j][p[f]]
            require(k==i and all(q[p[a]]==a for a in V),"inverse")
    orientation = {0:1}
    tree = [0]
    for i in tree:
        for j,p in g[i]:
            s = -orientation[i]*parity(p)
            if j not in orientation:
                tree.append(j)
            require(orientation.setdefault(j,s)==s,"orientation")
    require(len(tree)==n,"connected")
    # Connected components of ordered local edges under face identifications.
    unused = {(i,a,b) for i in tree for a in V for b in V if a!=b}
    edges = []
    while unused:
        comp = [min(unused)]
        unused.remove(comp[0])
        for i,a,b in comp:
            for f in set(V)-{a,b}:
                j,p = g[i][f]
                dst = j,p[a],p[b]
                if dst in unused:
                    comp.append(dst)
                    unused.remove(dst)
        for i,a,b in comp:
            require((i,b,a) in unused,"reversed edge")
            unused.remove((i,b,a))
        edges.append(comp)
    require(len(edges)==n,"edge count")

    shapes = []
    for i,(x,y) in enumerate(d['centers']):
        c = C(I(x*(Q//10**80)),I(y*(Q//10**80)))
        u = I(-RAD,RAD)
        z = Jet(c,c+C(u,u),{i:one})
        require(z.v.y.a>0,"shape sign")
        row = [z,(J1-z).inv(),J1-z.inv()]
        if orientation[i]<0:
            row[1],row[2] = row[2],row[1]
        shapes.append(row)
    def parameter(i,a,b):
        e = {a,b}
        if 0 not in e:
            e = set(V)-e
        return shapes[i][max(e)-1]
    eq = []
    for comp in edges[:-1]:
        z = J1
        for i,a,b in comp:
            z = z*parameter(i,a,b)
        eq.append(z-J1)

    # Horosphere triangles with the chosen vertex v at infinity.
    orders = {}
    def triangle(i,v):
        a,b,c = sorted(set(V)-{v})
        if parity([v,a,b,c])!=orientation[i]:
            b,c = c,b
        orders[i,v] = (a,b,c)
        return {a:J0,b:J1,c:parameter(i,v,a)}
    charts = {(0,0):triangle(0,0)}
    queue = [(0,0)]
    loops = {}
    for i,v in queue:
        X = charts[i,v]
        for f in V:
            if f==v:
                continue
            j,p = g[i][f]
            dest = j,p[v]
            a,b = sorted(set(V)-{v,f})
            if dest not in charts:
                T = triangle(*dest)
                factor = (X[b]-X[a])/(T[p[b]]-T[p[a]])
                charts[dest] = {h:X[a]+factor*(z-T[p[a]]) for h,z in T.items()}
                queue.append(dest)
            if [i,v,f] in [d['m'],d['l']]:
                Y = charts[dest]
                loops[i,v,f] = (X[b]-X[a]-(Y[p[b]]-Y[p[a]]), X[a].v-Y[p[a]].v)
    require(len(charts)==4*n,"one cusp")
    last,m = loops[tuple(d['m'])]
    _,l = loops[tuple(d['l'])]
    root(eq+[last])
    return {k:{a:z.v for a,z in t.items()} for k,t in charts.items()},orders,m,l

def det(x,y):
    return x.x*y.y-x.y*y.x

def change(T,i,v,w):
    X,Y = T[i,v],T[i,w]
    j = min(set(V)-{v,w})
    return (X[j]-X[w])*(Y[j]-Y[v])

def cusp(T,orders,m,l,d):
    h = I(d['height']*(Q//1000))
    require(h.a>0,"height")
    area2 = I(0)
    for key,X in T.items():
        i,v = key
        a,b,c = [X[k] for k in orders[key]]
        r = det(b-a,c-a)
        require(r.a>0,"orientation of triangle")
        area2 = area2+r
        require(((a-b)*(b-c)*(c-a)).norm().b < (I(4*Q)*r*r*h*h).a,"opposite face")
        for w in X:
            require(change(T,i,v,w).norm().b < (h*h*h*h).a,"corner collision")
    A = det(m,l)
    require(A.a>0 and A.b<area2.a,"basis index")
    require(m.norm().a>Q,"meridian")
    H2 = A*A*m.norm().recip()*(h*h).recip()
    lo,hi = (12002,12004) if len(T)==64 else (12408,12411)
    require(H2.a*10**6>lo**2*Q and H2.b*10**6<hi**2*Q,"height bounds")
    require((h*h*H2).a>Q,"transverse lattice gap")
    return lo,hi

# SL(2,C) matrices in row-major order.
def mul(M,N):
    a,b,c,d = M
    e,f,g,h = N
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def inv(M):
    a,b,c,d = M
    return d,-b,-c,a

def conj(M,N):
    return mul(mul(M,N),inv(M))

def representation(d,R,T,m,l):
    u = integer(d['sign'])*m
    require(abs(d['sign'])==1,"direction")
    n = len(R)
    first,i,j = d['seed']
    require(len({first,i,j})==3 and {first,i,j}<=set(range(n)),"seed indices")
    images = {first:(one,u,zero,one)}
    for idx,(t,v,w,k) in zip([i,j],d['charts'],strict=True):
        x = T[t,v][w]+integer(k)*m
        r = u/change(T,t,v,w)
        images[idx] = (one+x*r,-x*x*r,r,one-x*r)
    # Fill in missing generators in synchronous rounds.
    while len(images)<n:
        new = {}
        for a,(b,s) in enumerate(R):
            c = (a+1)%n
            if b in images:
                M = images[b] if s==1 else inv(images[b])
                if a in images and c not in images:
                    new[c] = conj(M,images[a])
                if c in images and a not in images:
                    new[a] = conj(inv(M),images[c])
        require(new,"generator coverage")
        images.update(new)
    W = one,zero,zero,one
    for k in range(n):
        a = (first+k)%n
        b,s = R[a]
        M = images[b] if s==1 else inv(images[b])
        err = mul(conj(M,images[a]),inv(images[(a+1)%n]))
        require(2*err[2].mag()*d['height'] < 1000*Q and err[1].mag()<Q,"Wirtinger relation")
        W = mul(M,W)
    t = W[1]/W[3]
    ratio = det(m,t)*det(m,l).recip()
    require((ratio.a>0 and ratio.b<2*Q) or (ratio.a> -2*Q and ratio.b<0),"parallel")
    return 1 if ratio.a>0 else -1

def check(name,d):
    def exact(o):
        if type(o) is int:
            return True
        return type(o) is list and all(exact(a) for a in o)
    require(all(exact(a) for a in d.values()),"integer inputs")
    circles,R = diagram(name,d)
    T,orders,m,l = triangulate(d)
    bounds = cusp(T,orders,m,l,d)
    degree = representation(d,R,T,m,l)
    return (circles,len(T)//4,bounds,degree)

def read(name):
    return json.loads((Path(__file__).resolve().parent/'two-knots'/(name+'.json')).read_text())

if __name__=='__main__':
    for name in PD:
        print(name,check(name,read(name)))
