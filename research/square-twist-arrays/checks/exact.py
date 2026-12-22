"""Generic exact checker for fully bent convex polygon meshes.

No square-twist formulas. Input: CCW face polygons on the uncreased sheet,
a face left face-up, and for each interior crease a Boolean variable with
sign giving whether the face-down side is above the face-up side. All
coordinates rational. Use without -O.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertion checking")


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def mul(t, a):
    return t*a[0], t*a[1]


def rot(a):
    return -a[1], a[0]


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def det(a, b, c):
    return cross(sub(b, a), sub(c, a))


def edges(poly):
    return zip(poly, poly[1:]+poly[:1])


def key(a, b):
    return tuple(sorted((a, b)))


def develop(faces, root, metric=1):
    # Coordinates (x,y) stand for Euclidean (x,y*sqrt(metric)).
    assert metric>0
    def perp(v):
        return -metric*v[1],v[0]
    incident = defaultdict(list)
    for f, poly in faces.items():
        assert len(poly)==len(set(poly))>=3
        for a,b in edges(poly):
            assert all(det(a,b,c)>0 for c in poly if c not in (a,b))
            incident[key(a,b)].append(f)
    assert all(len(fs)<=2 for fs in incident.values())
    # A simple boundary and opposite orientations on all interior
    # edges suffice for a connected disk mesh of convex faces here.
    boundary={}
    for (a,b),fs in incident.items():
        directions=[(a,b) in edges(faces[f]) for f in fs]
        if len(fs)==2:
            assert directions[0]!=directions[1]
        else:
            u,v=(a,b) if directions[0] else (b,a)
            assert u not in boundary
            boundary[u]=v
    assert len(atoms({key(*p) for p in boundary.items()}))==len(boundary)
    start=cur=next(iter(boundary))
    while cur in boundary:
        cur=boundary.pop(cur)
    assert cur==start and not boundary
    dev = {root: dict(zip(faces[root],faces[root]))}
    parity = {root:1}
    queue = [root]
    for f in queue:
        for a,b in edges(faces[f]):
            for g in incident[key(a,b)]:
                if g==f:
                    continue
                # Develop g with the given edge image and reversed orientation.
                u = sub(b,a)
                v = sub(dev[f][b],dev[f][a])
                w = perp(u)
                norm = cross(u,w)
                assert norm == cross(v,perp(v)) > 0
                pts = {}
                for c in faces[g]:
                    r = sub(c,a)
                    p = mul(F(cross(r,w),norm),v)
                    q = mul(F(-parity[f]*cross(u,r),norm),perp(v))
                    pts[c] = add(dev[f][a],add(p,q))
                if g in dev:
                    assert pts==dev[g] and parity[g]==-parity[f]
                else:
                    queue.append(g)
                    dev[g],parity[g] = pts,-parity[f]
    assert dev.keys()==faces.keys()
    polygons = {f:[d[p] for p in faces[f]][::parity[f]] for f,d in dev.items()}
    crease = defaultdict(list)
    for (a,b),fs in incident.items():
        if len(fs)==2:
            f,g=sorted(fs,key=lambda h:-parity[h])
            crease[key(dev[f][a],dev[f][b])].append((f,g))
    return polygons,crease


def atoms(segs):
    # Cut segments at endpoints, transverse intersections, and the ends
    # of collinear overlaps. Return unique open pieces by their closures.
    cuts={s:set(s) for s in segs}
    for ((a,b),ac),((c,d),bc) in combinations(cuts.items(),2):
        if any(max(a[i],b[i])<min(c[i],d[i]) or
               max(c[i],d[i])<min(a[i],b[i]) for i in (0,1)):
            continue
        u,v=sub(b,a),sub(d,c)
        den=cross(u,v)
        if den:
            t=F(cross(sub(c,a),v),den)
            r=F(cross(sub(c,a),u),den)
            if 0<=t<=1 and 0<=r<=1:
                p=add(a,mul(t,u))
                ac.add(p)
                bc.add(p)
        elif det(a,b,c)==0:
            ac.update(p for p in (c,d) if a<=p<=b)
            bc.update(p for p in (a,b) if c<=p<=d)
    out=defaultdict(set)
    for s,pts in cuts.items():
        path=sorted(pts)
        for e in zip(path,path[1:]):
            if e[0]<e[1]:
                out[e].add(s)
    return out


class Arrangement:
    def __init__(self, faces, root, labels, metric=1):
        polys,creases=develop(faces,root,metric)
        self.polarity={fg:labels(*fg) for group in creases.values() for fg in group}
        self.bits=sorted(set(i for i,sign in self.polarity.values()))
        self.cells=set()
        self.tt=set()
        self.tort=set()
        segs={key(a,b) for poly in polys.values() for a,b in edges(poly)}
        pieces=atoms(segs)
        boxes={f:[(min(t),max(t)) for t in zip(*poly)] for f,poly in polys.items()}
        self.pieces=len(pieces)
        # Each region carrying paper touches some piece. A lexicographic
        # infinitesimal normal displacement picks each incident region.
        for (a,b),ss in pieces.items():
            mid=mul(F(1,2),add(a,b))
            n=rot(sub(b,a))
            active={1:set(),-1:set()}
            for f,poly in polys.items():
                if any(not lo<=v<=hi for (lo,hi),v in zip(boxes[f],mid)):
                    continue
                tests=[(det(c,d,mid),cross(sub(d,c),n)) for c,d in edges(poly)]
                for side in active:
                    if all(x>0 or (x==0 and side*y>0) for x,y in tests):
                        active[side].add(f)
            through=active[1]&active[-1]
            folds=[fg for s in ss for fg in creases.get(s,[])]
            for cell in active.values():
                if cell:
                    self.cells.add(tuple(sorted(cell)))
                pairs=[fg for fg in folds if fg[0] in cell]
                for f,g in pairs:
                    assert g in cell and not through.intersection((f,g))
                    self.tort.update((f,g,h) for h in through)
                for p,q in combinations(sorted(pairs),2):
                    self.tt.add(p+q)
        self.pairs={p for c in self.cells for p in combinations(c,2)}
        self.trip={p for c in self.cells for p in combinations(c,3)}

    def __repr__(self):
        return ' '.join('%s=%d'%(k, len(getattr(self,k))) for k in
                        ('bits','cells','pairs','trip','tort','tt'))

    def constraints(self):
        # Literals are (f,g) meaning f is below g. These clauses forbid
        # every bad order, independent of any particular construction.
        for f,g,h in sorted(self.trip):
            yield ((f,g),(g,h),(h,f))
            yield ((g,f),(h,g),(f,h))
        for f,g,h in sorted(self.tort):
            yield ((f,h),(h,g))
            yield ((h,f),(g,h))
        for f,g,h,j in sorted(self.tt):
            # Odd number of comparisons across the two pairs = interleaving.
            for bits in product((0,1),repeat=4):
                if sum(bits)%2:
                    yield tuple(p[::1-2*b] for p,b in zip(
                        [(f,h),(g,h),(f,j),(g,j)],bits))

    def impossible(self, signs):
        return self.witness(signs) is None

    def witness(self, signs):
        # Complete case split with unit propagation over pair comparisons.
        ids={p:i for i,p in enumerate(sorted(self.pairs),1)}
        def lit(p):
            return ids[p] if p in ids else -ids[p[::-1]]
        clauses=[tuple(map(lit,c)) for c in self.constraints()]
        units={lit(fg)*sign*signs[i] for fg,(i,sign) in self.polarity.items()}
        assert all(signs[i] in (-1,1) for i in self.bits)
        def solve(clauses,units,chosen):
            while units:
                if any(-u in units for u in units):
                    return None
                chosen=chosen|units
                rest=[]
                new=set()
                for c in clauses:
                    if not units.isdisjoint(c):
                        continue
                    r=tuple(x for x in c if -x not in units)
                    if not r:
                        return None
                    if len(r)==1:
                        new.add(r[0])
                    else:
                        rest.append(r)
                clauses,units=rest,new
            if not clauses:
                return chosen
            v=min(clauses,key=len)[0]
            ans=solve(clauses,{v},chosen)
            return ans if ans is not None else solve(clauses,{-v},chosen)
        ans=solve(clauses,units,set())
        if ans is None:
            return None
        return {p:i in ans for p,i in ids.items()}

    def verify(self, order):
        # Enumerate all local sign words, storing each pair's comparison
        # function as its exact reduced truth table. Equality of these
        # functions checks continuation for ALL global assignments.
        tables={}
        words=0
        for cell in sorted(self.cells):
            bits=sorted({i for (f,g),(i,s) in self.polarity.items() if g in cell})
            data={p:[] for p in combinations(cell,2)}
            for signs in product((-1,1),repeat=len(bits)):
                stack=order(set(cell),dict(zip(bits,signs)))
                assert tuple(sorted(stack))==cell,(cell,stack)
                words+=1
                index={f:i for i,f in enumerate(stack)}
                for f,g in data:
                    data[f,g].append(index[f]<index[g])
            for pair,values in data.items():
                fn=reduce_table(bits,values)
                assert tables.setdefault(pair,fn)==fn,(pair,cell,fn,tables[pair])
        self.tables=tables
        self.verify_tables(tables)
        return words

    def verify_tables(self,tables):
        assert self.pairs<=tables.keys()
        def table(p):
            bits,vals=tables[key(*p)]
            return bits,vals if p[0]<p[1] else tuple(not v for v in vals)
        for p,(i,sign) in self.polarity.items():
            assert table(p)==((i,),(sign<0,sign>0)),(p,i,sign,table(p))
        for clause in self.constraints():
            parts=[table(p) for p in clause]
            bits=sorted(set().union(*(b for b,v in parts)))
            for signs in product((0,1),repeat=len(bits)):
                env=dict(zip(bits,signs))
                assert any(v[sum(env[i]<<j for j,i in enumerate(reversed(b)))]
                           for b,v in parts),(clause,env)


def reduce_table(bits, values):
    bits=list(bits)
    for j in reversed(range(len(bits))):
        mask=1<<(len(bits)-1-j)
        if all(x==values[i^mask] for i,x in enumerate(values)):
            values=[x for i,x in enumerate(values) if not i&mask]
            bits.pop(j)
    return tuple(bits),tuple(values)
