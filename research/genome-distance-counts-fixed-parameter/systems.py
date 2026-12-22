"""Construct the polynomial systems in proof.md section 3, independently of n."""
from collections import defaultdict
from functools import cache
from itertools import combinations, count, product
from math import gcd, prod, comb

from boxes import add, dot, unit, linear, faces


@cache
def powers(d, s):
    if s < 0:
        return ()
    if d == 0:
        return ((),) if s == 0 else ()
    return tuple((i,)+p for i in range(s+1) for p in powers(d-1, s-i))


def evaluate(mon, point):
    return prod(a**e for a,e in zip(point, mon))


def eliminate(rows):
    """Yield indices of independent rows as they enter an integer echelon basis."""
    pivots = {}
    for i,row in enumerate(rows):
        v = list(row)
        for j,w in pivots.items():
            if v[j]:
                a,b = w[j],v[j]
                v = [a*x-b*y for x,y in zip(v,w)]
        if any(v):
            g = gcd(*v)
            pivots[next(j for j,x in enumerate(v) if x)] = [x//g for x in v]
            yield i


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * a * det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,a in enumerate(rows[0]) if a)


def neg(v):
    return tuple(-x for x in v)


def pos(v):
    return tuple(max(0,x) for x in v)


@cache
def circuits(cols):
    """A minimal support arises by imposing d-1 independent zero rows."""
    d = len(cols)
    out = set()
    for i,g in enumerate(cols):
        out.add((unit(d,i),g,(0,)*len(g)))
    for rows in combinations(zip(*cols),d-1):
        v = tuple((-1)**j * det([r[:j]+r[j+1:] for r in rows]) for j in range(d))
        g = gcd(*v)
        if g:
            c = tuple(x//g for x in v)
            delta = linear(c,cols,(0,)*len(cols[0]))
            assert any(delta)
            if sum(delta)<0 or (sum(delta)==0 and delta<neg(delta)):
                c,delta = neg(c),neg(delta)
            out.add((c,pos(delta),pos(neg(delta))))
    return sorted(out, key=lambda t:(sum(t[2]),sum(t[1]),t[0]))


def multiply(p, r):
    out = defaultdict(int)
    for a,c in p.items():
        for b,e in r.items():
            out[add(a,b)] += c*e
    return {a:c for a,c in out.items() if c}


def moment_poly(cols, start, falling, shift, alpha):
    """p(l+shift) times v(l) falling-factorial to the given powers."""
    d = len(cols)
    zero = (0,)*d
    p = {zero:1}
    for i,t in enumerate(alpha):
        for _ in range(t):
            p = multiply(p,{zero:shift[i],unit(d,i):1})
    for j,t in enumerate(falling):
        r = {unit(d,i):col[j] for i,col in enumerate(cols) if col[j]}
        for k in range(t):
            r[zero] = start[j]-k
            p = multiply(p,r)
    return p


def restrict_poly(poly, lo, fixed):
    result = defaultdict(int)
    for alpha,k in poly.items():
        terms = {():k}
        for i,t in enumerate(alpha):
            if i == fixed:
                terms = {p:v*lo[i]**t for p,v in terms.items()}
            else:
                terms = {p+(j,):v*comb(t,j)*lo[i]**(t-j)
                         for p,v in terms.items() for j in range(t+1)
                         if j==t or lo[i]}
        for a,v in terms.items():
            result[a] += v
    return {a:v for a,v in result.items() if v}


@cache
def select(cols, request):
    # Select independent rows after the limiting specialization of (7).
    d = len(cols)
    zero = (0,)*d
    for M in count(max(1,request)):
        options = []
        rows = []
        for c,a,b in circuits(cols):
            for alpha in powers(d,M-sum(a)):
                p = moment_poly(cols,(0,)*len(a),a,zero,alpha)
                rows.append([p.get(t,0) for t in powers(d,M)])
                options.append((c,a,b,alpha))
        idx = list(eliminate(rows))
        if len(idx)==len(powers(d,M)):
            return M, [options[i] for i in idx]


class System:
    def __init__(self, box, request):
        self.box = box
        d = len(box.cols)
        self.zero = (0,)*d
        self.one = (0,)*(len(box.start)+1)
        self.deps = set()
        self.eq = []
        if not d:
            self.M = 0
            self.basis = [()]
            return
        self.M,selected = select(box.cols,request)
        self.basis = [p for i in range(self.M+1) for p in powers(d,i)]
        self.low = len(self.basis)-len(powers(d,self.M))
        for p in self.basis[:self.low]:
            # The m part of (6) is added numerically at each index.
            row = {add(p,unit(d,j)):-sum(col) for j,col in enumerate(box.cols)}
            row[p] = -sum(box.start)
            self.eq.append([(box,0,self.one,row)])
        for c,a,b,alpha in selected:
            D = sum(a)-sum(b)
            e = dot(c,box.scores)
            row = []
            # Each term on the left, with multiplier (m)_lag A^mon[:-1] z^mon[-1].
            for sign,lag,mon,fall,shift,cut in (
                (1,0,b+(max(0,-e),),a,self.zero,c),
                (-1,D,a+(max(0,e),),b,c,neg(c))):
                p = moment_poly(box.cols,box.start,fall,shift,alpha)
                p = {u:s*sign for u,s in p.items()}
                row.append((box,lag,mon,p))
                for child,lo,i in faces(box,cut):
                    r = restrict_poly(p,lo,i)
                    if r:
                        self.deps.add(child)
                        row.append((child,lag,mon,{u:-s for u,s in r.items()}))
            self.eq.append(row)
        assert len(self.eq)==len(self.basis)

    def matrix(self, point, m, top=False):
        offset = self.low if top else 0
        basis = self.basis[offset:]
        out = []
        for i,row in enumerate(self.eq[offset:]):
            vals = [0]*len(basis)
            if not top and i<self.low:
                vals[i] = m
            for src,lag,mon,poly in row:
                if src==self.box and not lag:
                    factor = evaluate(mon,point)
                    for j,alpha in enumerate(basis):
                        vals[j] += factor*poly.get(alpha,0)
            out.append(vals)
        return out

    def regular_top(self, point):
        if not self.box.cols:
            return True
        mat = self.matrix(point,0,top=True)
        return len(list(eliminate(mat)))==len(mat)


def compile_systems(roots):
    requests = {b:0 for b in roots}
    systems = {}
    while requests:
        b = max(requests,key=lambda x:len(x.cols))
        s = systems[b] = System(b,requests.pop(b))
        for child in sorted(s.deps):
            requests[child] = max(requests.get(child,0),s.M)
    size = len(roots[0].start)
    # Zero centers reduce work if the top minors remain invertible.
    def candidates():
        yield from product(range(2),repeat=size+1)
        for bound in count(1):
            for a in product(range(1,bound+1),repeat=size):
                if max(a)==bound:
                    yield a+(1,)
    point = next(t for t in candidates() if all(s.regular_top(t)
                                                  for s in systems.values()))
    return point,list(reversed(systems.values()))
