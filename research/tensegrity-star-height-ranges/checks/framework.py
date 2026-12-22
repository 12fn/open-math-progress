"""Exact Cartesian checks. No Fourier modes, analytic inertia formulas, or CAS."""
from fractions import Fraction as F
from math import isqrt


class Q:
    # Rational + rational * sqrt(D). Set D once per framework.
    D = None

    def __init__(self, a=0, b=0):
        if isinstance(a, Q):
            self.a, self.b = a.a, a.b
        else:
            self.a, self.b = F(a), F(b)

    @staticmethod
    def sqrt(d):
        assert d > 0
        x = F(isqrt(d.numerator),isqrt(d.denominator))
        Q.D = d
        return Q(x) if x*x == d else Q(0,1)

    def __add__(self, z):
        z = Q(z)
        return Q(self.a+z.a,self.b+z.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a,-self.b)

    def __sub__(self,z):
        return self+(-z)

    def __rsub__(self,z):
        return z+(-self)

    def __mul__(self,z):
        z = Q(z)
        a,b = self.a,self.b
        return Q(a*z.a+b*z.b*self.D, a*z.b+b*z.a)

    __rmul__ = __mul__

    def __truediv__(self,z):
        z = Q(z)
        norm = z.a*z.a-z.b*z.b*self.D
        return self*Q(z.a/norm,-z.b/norm)

    def __bool__(self):
        return bool(self.a or self.b)

    def sign(self):
        a,b = self.a,self.b
        if a*b>=0:
            return (a+b>0)-(a+b<0)
        t = a*a-self.D*b*b
        assert t
        return 1 if a*t>0 else -1


def kernel(rows):
    m = len(rows[0])
    work = [list(map(Q,row)) for row in rows]
    pivot = []
    basis = []
    for j in range(m):
        h = len(pivot)
        i = next((i for i in range(h,len(work)) if work[i][j]),None)
        if i is None:
            continue
        work[i],work[h] = work[h],work[i]
        col = work[h][j]
        work[h] = [x/col for x in work[h]]
        for i,r in enumerate(work):
            if i==h or not r[j]:
                continue
            work[i] = [x-r[j]*y for x,y in zip(r,work[h])]
        pivot.append(j)
    for j in set(range(m))-set(pivot):
        t = [Q()]*m
        t[j] = Q(1)
        for i,k in enumerate(pivot):
            t[k] = -work[i][j]
        basis.append(t)
    return basis


def psd_rank(M):
    # Return -1 if indefinite or negative, rank otherwise.
    rank = 0
    while M:
        i = next((i for i,r in enumerate(M) if r[i]),None)
        if i is None:
            return -1 if any(any(r) for r in M) else rank
        if M[i][i].sign()<0:
            return -1
        v = M[i]
        ids = [j for j in range(len(v)) if j!=i]
        M = [[M[j][k]-v[j]*v[k]/v[i] for k in ids] for j in ids]
        rank += 1
    return rank


def solve(n,H,g):
    # Cartesian triples (x,y*sqrt(h),z); metric diag(1,h,1).
    h = 1 if n==4 else 3
    metric = (1,h,1)
    C,S = {3:(F(-1,2),F(1,2)),4:(F(0),F(1)),6:(F(1,2),F(1,2))}[n]
    assert C*C+h*S*S==1
    def step(x,y):
        return C*x-h*S*y,S*x+C*y
    # Twist from normalizing the weighted resultant in plan.
    G = g/H
    q = (G+Q.sqrt(G*G+2*(1+2*G)/(1-C)))/2
    p = q-G
    u,v = Q(1),Q(0)
    w,t = (q*C-p)/(1+G),-q*S/(1+G)
    assert not (w*w+h*t*t-1)
    top,bot = [],[]
    for _ in range(n):
        top.append((u,v,H))
        bot.append((w,t,0))
        u,v = step(u,v)
        w,t = step(w,t)
    pts = top+bot+[(0,0,H+g),(0,0,-g)]
    edges = []
    for i in range(n):
        edges.extend([(i,2*n,1),(i+n,2*n+1,1),
                      (i,i+n,-1),(i,n+(i+1)%n,1)])
    if g:
        edges.append((2*n,2*n+1,1 if g<0 else -1))
    m = 3*len(pts)
    rows = []
    for i,j,_ in edges:
        row = [Q()]*m
        for k in range(3):
            value = metric[k]*(pts[i][k]-pts[j][k])
            row[3*i+k],row[3*j+k] = value,-value
        rows.append(row)
    # Recover ALL equilibrium stresses from the transpose.
    stress, = kernel(list(zip(*rows)))
    stress = [r/stress[0] for r in stress]
    for r,(_,_,sign) in zip(stress,edges):
        assert r.sign()==sign
    assert not (stress[2]+p) and not (stress[3]-q)
    if g:
        assert not (stress[-1]+n*g/(H+2*g))
    # Full mechanism basis including all six Euclidean motions.
    basis = kernel(rows)
    assert len(basis)==m-len(edges)+1
    # Assemble stress Laplacian in the original coordinates.
    L = [[Q()]*m for _ in range(m)]
    for r,(i,j,_) in zip(stress,edges):
        for k in range(3):
            a,b = 3*i+k,3*j+k
            e = metric[k]*r
            L[a][a] += e
            L[b][b] += e
            L[a][b] -= e
            L[b][a] -= e
    def dot(u,v):
        return sum((x*y for x,y in zip(u,v) if x and y),Q())
    products = [[dot(r,v) for r in L] for v in basis]
    gram = [[dot(w,v) for v in basis] for w in products]
    rank = psd_rank(gram)
    assert rank==-1 or rank==len(basis)-6
    return rank>=0


def test():
    nchecks=0
    for n,g,tests in [
        (4,'-.21',[(422,1),(440,1),(460,0),(500,0),(600,0),(610,1),(700,1),(2000,1)]),
        (4,'.1',[(1,1),(100,0),(2000,1)]),
        (4,'0',[(450,0),(460,1)]),
        (6,'0',[(866,0),(867,1)]),
        (3,'.1',[(1,1),(200,1)]),
        (3,'-.17',[(341,1),(1500,1)]),
        (6,'-.1',[(220,0),(2000,1)]),
    ]:
        print(n,g,end=' ',flush=True)
        for j,want in tests:
            good = solve(n,F(j,1000),F(g))
            assert good==want,(n,g,j,good)
            print(str(j)+('+' if good else '-'),end=' ',flush=True)
            nchecks+=1
        print()
    print('OK ',nchecks,'full frameworks (height in thousandths, + stable, - negative direction)')


if __name__=='__main__':
    test()

