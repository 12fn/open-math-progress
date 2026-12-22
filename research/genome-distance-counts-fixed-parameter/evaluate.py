"""Exact evaluation of the polynomial systems. Python 3.10+, standard library."""
from collections import defaultdict
from fractions import Fraction
from math import factorial, lcm, prod, perm

from boxes import boxes
from systems import compile_systems, evaluate


def accumulate(dest, source, scale=1):
    if scale:
        for key,x in source.items():
            v = dest.get(key,0)+scale*x
            if v:
                dest[key] = v
            else:
                dest.pop(key,None)


def divide(x, y):
    a,b = divmod(x,y)
    if b:
        raise ArithmeticError((x,y))
    return a


def inverse(mat):
    """Sparse exact Gauss-Jordan. Clear denominators separately on each row."""
    size = len(mat)
    rows = [{j:Fraction(v) for j,v in enumerate(row) if v} for row in mat]
    right = [{j:Fraction(1)} for j in range(size)]
    for i in range(size):
        p = next((p for p in range(i,size) if i in rows[p]),None)
        if p is None:
            return None
        for a in rows,right:
            a[i],a[p] = a[p],a[i]
        pivot = rows[i][i]
        if pivot != 1:
            for a in rows,right:
                a[i] = {j:v/pivot for j,v in a[i].items()}
        for j in range(size):
            if i!=j and i in rows[j]:
                mult = -rows[j][i]
                accumulate(rows[j],rows[i],mult)
                accumulate(right[j],right[i],mult)
    ans = []
    for row in right:
        d = lcm(*(x.denominator for x in row.values()))
        ans.append((d,[(i,int(v*d)) for i,v in row.items()]))
    return ans


def solve(inv, rhs):
    ans = []
    for d,row in inv:
        p = {}
        for i,v in row:
            if i in rhs:
                accumulate(p,rhs[i],v)
        if d!=1:
            p = {k:divide(v,d) for k,v in p.items()}
        ans.append(p)
    return ans


ONE = (0,0,0,0,0)  # T, Z, x, y, w


class Ring:
    def __init__(self,n,q,point):
        self.n,self.q,self.point = n,q,point
        self.S = [(1<<j)*factorial(j) for j in range(n+1)]
        self.mult = [[self.S[d+j]//(2*j*self.S[d]) if j else 0
                      for j in range(n-d+1)] for d in range(n+1)]

    def multiply(self,p,mon):
        """Multiply by a monomial in (A_2,...,A_(q-1),z) after substitution."""
        for i,power in enumerate(mon):
            for _ in range(power):
                if not p:
                    return {}
                a = defaultdict(int)
                accumulate(a,p,self.point[i])
                if i==len(mon)-1:
                    for (t,z,x,y,w),v in p.items():
                        if z < self.n:
                            a[t,z+1,x,y,w] += v
                else:
                    for (t,z,x,y,w),v in p.items():
                        d = x+y+w
                        for j in range(i+2,self.n-d+1,self.q):
                            value = v*self.mult[d][j]
                            a[t+1,z,x+j,y,w] += value
                            a[t+1,z,x,y+j,w] += value
                            a[t+1,z,x,y,w+j] -= 2*value
                p = {k:v for k,v in a.items() if v}
        return p


def parameters(box,m):
    """Used only on exceptional indices and point boxes."""
    def visit(i,left,v):
        if i==len(box.cols):
            if left==0:
                yield v
            return
        stride = sum(box.cols[i])
        for t in range(left//stride+1):
            yield from visit(i+1,left-t*stride,v+(t,))
    yield from visit(0,m-sum(box.start),())


def direct(ring,s,m):
    out = {a:{} for a in s.basis}
    for l in parameters(s.box,m):
        b,score = s.box.translate(l)
        p = ring.multiply({ONE:factorial(m)//prod(map(factorial,b))},b+(score,))
        for alpha in s.basis:
            accumulate(out[alpha],p,evaluate(alpha,l))
    return out


def equations(ring,system,m,values,inv):
    """Solve by increasing combined T,Z degree. Include off-constant corrections."""
    box = system.box
    pending = {}
    corrections = []

    def push(i,p,scale):
        for key,v in p.items():
            degree = key[0]+key[1]
            row = pending.setdefault(degree,{}).setdefault(i,{})
            row[key] = row.get(key,0)+v*scale

    def combine(data,poly):
        p = {}
        for alpha,c in poly.items():
            accumulate(p,data[alpha],c)
        return p

    for i,row in enumerate(system.eq):
        for src,lag,mon,poly in row:
            if src==box and not lag:
                if any(mon):
                    corrections.append((i,mon,poly,evaluate(mon,ring.point)))
            elif m>=lag:
                p = combine(values[src,m-lag],poly)
                push(i,ring.multiply(p,mon),-perm(m,lag))

    out = {a:{} for a in system.basis}
    while pending:
        degree = min(pending)
        rhs = pending.pop(degree)
        layer = dict(zip(system.basis,solve(inv,rhs)))
        for a,p in layer.items():
            out[a].update(p)
        for i,mon,poly,scalar in corrections:
            p = combine(layer,poly)
            if p:
                residual = ring.multiply(p,mon)
                accumulate(residual,p,-scalar)
                if any(k[0]+k[1]<=degree for k in residual):
                    raise ArithmeticError('nontriangular correction')
                push(i,residual,-1)
    return out


def residual(n,q,roots=None,center=None,check=False,stats=None):
    """Return n! times the residual exponential sum in S-scaled coordinates."""
    if q<=2:
        return {ONE:factorial(n)},0
    roots = boxes(q) if roots is None else roots
    point,systems = compile_systems(roots)
    if center is not None:
        if not all(s.regular_top(center) for s in systems):
            raise ValueError('bad center')
        point = center
    ring = Ring(n,q,point)
    lag = max([term[1] for s in systems for row in s.eq for term in row]+[0])
    if stats is not None:
        stats.update(point=point,systems=len(systems),lag=lag,regular=0,singular=0)
    values = {}
    answer = {}
    limit = n//2  # all residual lengths are at least two
    for m in range(limit+1):
        for s in systems:
            b = s.box
            if m>lag:
                del values[b,m-lag-1]
            if m<sum(b.start):
                val = {a:{} for a in s.basis}
            elif not b.cols:
                val = direct(ring,s,m)
            else:
                inv = inverse(s.matrix(point,m))
                if inv is None:
                    val = direct(ring,s,m)
                    if stats is not None:
                        stats['singular'] += 1
                else:
                    val = equations(ring,s,m,values,inv)
                    if stats is not None:
                        stats['regular'] += 1
                    if check and val!=direct(ring,s,m):
                        raise ArithmeticError(('moment',m,b))
            values[b,m] = val
        for b in roots:
            p = values[b,m][(0,)*len(b.cols)]
            selected = {(0,z,x,y,w):v for (t,z,x,y,w),v in p.items() if t==m}
            accumulate(answer,selected,factorial(n)//factorial(m))
    return answer,point[-1]
