"""Exact check of the face and volume certificate (standard library only).

usage: check.py [certificate]     default: certificates/certificate.json
The method is explained in proof.md, sections 3 and 4."""
from fractions import Fraction
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from functools import cache
from math import prod
from pathlib import Path
import json
import sys

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

# Expand rectangles directly using the monomial substitution for w.
R, C = range(4), range(3)
free = list(product(range(3), range(2)))
G = [2,3,5,7]
H = [11,13,17]
W = [[1,1,19], [1,1,23], [1,1,29], [31,37,41]]
def rectangle(I,J):
    coeff = prod(G[i] for i in I)*prod(H[j] for j in J)
    ex = [0]*6
    for i,j in product(I,J):
        coeff *= W[i][j]
        for k,(u,v) in enumerate(free):
            if (i,j)==(u,v) or (i,j)==(3,2):
                ex[k] += 1
            if (i,j)==(u,2) or (i,j)==(3,v):
                ex[k] -= 1
    return tuple(ex), coeff

def complement(I,U):
    return tuple(x for x in U if x not in I)

# P indexed by row, N by missing row, Q by row pair, column fastest.
labels = [list(product(combinations(R,a),C)) for a in [1,1,2]]
points, coeffs = [], []
for s,L in enumerate(labels):
    A,B = [],[]
    for I,j in L:
        if s==1:
            I = complement(I,R)
        v,c = rectangle(I,[j])
        w,d = rectangle(complement(I,R),complement([j],C))
        require(v==w, 'complement exponent')
        A.append(v)
        B.append((c,d))
    require(len(set(A))==len(A) and not any(map(sum,zip(*A))), 'support')
    points.append(A)
    coeffs.append(B)

def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def integer_vector(a,n):
    return type(a)==list and len(a)==n and all(type(t)==int for t in a)

# A face records ALL maximizing indices, component by component.
top = tuple(frozenset(range(len(A))) for A in points)
def exposed(n):
    require(integer_vector(n,6) and any(n), 'normal')
    face = []
    for A in points:
        h = [dot(n,v) for v in A]
        face.append(frozenset(i for i,x in enumerate(h) if x==max(h)))
    return tuple(face)

actions = []
for sigma,tau in product(permutations(R),permutations(C)):
    actions.append([[L.index((tuple(sorted(sigma[i] for i in I)),tau[j]))
                     for I,j in L] for L in labels])

def orbit(F):
    return {tuple(frozenset(p[i] for i in I) for p,I in zip(action,F))
            for action in actions}

# Retain original independent rows and an invertible column minor.
def independent(rows):
    B, echelon, pivots = [], [], []
    for r in rows:
        v = r
        for b,j in zip(echelon,pivots):
            if v[j]:
                v = tuple(b[j]*x-v[j]*y for x,y in zip(v,b))
        if any(v):
            pivots.append(next(j for j,x in enumerate(v) if x))
            echelon.append(v)
            B.append(r)
    return B,pivots

def anchor(F):
    if F==top: return [(0,)*6]*3
    return [A[min(I)] for A,I in zip(points,F)]

@cache
def frame(F):
    return independent(diff(A[j],a) for A,I,a in zip(points,F,anchor(F)) for j in sorted(I))

def dim(F):
    return len(frame(F)[0])

def meet(F,G):
    return tuple(x&y for x,y in zip(F,G))

# For a known face, intersect with the parent's proposed facets.
# All nonempty intersections are true faces. Keep codimension one.
# Verify completeness bottom-up by checking BOTH neighbors of every ridge.
children = {}
def certify(F, candidates):
    if F in children:
        return
    d = dim(F)
    if d==0:
        children[F] = set()
        return
    cuts = {meet(F,T) for T in candidates}
    fs = {T for T in cuts if all(T) and dim(T)==d-1}
    children[F] = fs
    require(len(fs)>=d+1,'too few facets')
    for T in fs:
        certify(T,fs)
    if d==1:
        require(len(fs)==2,'segment')
    else:
        closed(fs)

def closed(fs):
    incidences = Counter(E for T in fs for E in children[T])
    require(incidences and set(incidences.values())=={2},'open ridge')

# Integer determinant by fraction-free elimination
def det(rows):
    a = [list(row) for row in rows]
    n = len(a)
    sign,prev = 1,1
    for j in range(n-1):
        i = next((i for i in range(j,n) if a[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[i],a[j] = a[j],a[i]
            sign *= -1
        for i in range(j+1,n):
            for k in range(j+1,n):
                v,r = divmod(a[j][j]*a[i][k]-a[i][j]*a[j][k],prev)
                require(r==0,'non-exact division')
                a[i][k] = v
        prev = a[j][j]
    return sign*a[-1][-1]

# d! times volume in the frame of F. The top frame is the identity.
# Only exponents <= (2,2,2) can contribute to the coefficient we need.
def accumulate(out,F,T,mult=1):
    if F==top:
        cols = range(6)
        denom = 1
    else:
        B,cols = frame(F)
        denom = abs(det([[v[j] for j in cols] for v in B]))
    rows = [[v[j] for j in cols] for v in frame(T)[0]]
    for i,(a,b) in enumerate(zip(anchor(F),anchor(T))):
        num = abs(det(rows+[[b[j]-a[j] for j in cols]]))
        if num:
            factor = Fraction(num*mult,denom)
            for exp,c in volume(T).items():
                if exp[i]<2:
                    nxt = list(exp)
                    nxt[i] += 1
                    out[tuple(nxt)] += factor*c

@cache
def volume(F):
    if dim(F)==0:
        return {(0,0,0):1}
    out = defaultdict(Fraction)
    for T in children[F]:
        accumulate(out,F,T)
    return out

def large(F):
    return min(map(len,F))>=3

def geometry(normals):
    require(all(dim(tuple(U if i==k else frozenset([0]) for i,U in enumerate(top)))==6
                for k in range(3)), 'support dimension')
    reps = [exposed(n) for n in normals]
    facets = set()
    for F in reps:
        require(dim(F)==5,'not facet')
        O = orbit(F)
        require(not (facets & O),'duplicate orbit')
        facets.update(O)
    total = 0
    remaining = set()
    for F in reps:
        certify(F,facets)
        # Transfer the verified ridge lists under every site permutation.
        for action in actions:
            def send(T):
                return tuple(frozenset(p[i] for i in I) for p,I in zip(action,T))
            U = send(F)
            ridges = set(map(send,children[F]))
            require(children.setdefault(U,ridges)==ridges,'ridge mismatch')
        # Use the origin as apex at top level (see anchor).
        subtotal = defaultdict(Fraction)
        accumulate(subtotal,top,F,len(orbit(F)))
        c = subtotal[(2,2,2)]
        total += c
        print(*('%2d'%x for x in normals[reps.index(F)]), '  orbit %3d'%len(orbit(F)),
              '  ridges %2d'%len(children[F]), '  contribution',c)
    closed(facets)
    require(total==90*1128,'volume')
    print(len(facets),'facets, normalized coefficient',total,'mixed volume',total/90)
    # Intersect all facets that can still contain a large face.
    todo = {F for F in facets if large(F)}
    while todo:
        F = todo.pop()
        remaining.add(F)
        for G in facets:
            U = meet(F,G)
            if large(U) and U not in remaining:
                todo.add(U)
    print(len(remaining),'proper faces with at least three terms per support')
    return remaining

# Matrix verification over Q. The residue is only a compact fingerprint.
def face_test(F,bases,t,L,terms,expected):
    order = sorted(range(3), key=lambda j:len(F[j]))
    D,values = [],[]
    for j in order[:2]:
        ids = sorted(F[j])
        require(len(ids)==3,'need a triple')
        u,v,w = (coeffs[j][i] for i in ids)
        y = [det([v,w]),det([w,u]),det([u,v])]
        for i,r in zip(ids[1:],y[1:]):
            D.append(diff(points[j][i],points[j][ids[0]]))
            values.append(Fraction(r,y[0]))

    def vector(v):
        require(integer_vector(v,4),'integer relation')
        return tuple(dot(v,col) for col in zip(*D))
    def character(v):
        return prod(x**a for x,a in zip(values,v))

    require(integer_vector(t,6) and len(bases) in (1,2) and
            all(integer_vector(b,6) for b in bases),'monomial bases')
    m = 3 if any(t) else 1
    require(tuple(m*x for x in t)==vector(L),'torsion relation')
    z = character(L)
    j = order[2]
    require(len(terms)==len(F[j]),'missing term')
    size = m*len(bases)
    M = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for i,(a,k,v) in zip(sorted(F[j]),terms):
        require(type(a)==type(k)==int and 0<=a<len(bases) and 0<=k<m,'term index')
        exponent = tuple(x+k*y+b for x,y,b in zip(bases[a],t,vector(v)))
        require(exponent==points[j][i],'term relation')
        scale = character(v)
        for r in range(len(bases)):
            for h in range(m):
                carry,remainder = divmod(h+k,m)
                M[r*m+h][a*m+remainder] += coeffs[j][i][r]*scale*z**carry
    # Clear rows to apply integer determinant.
    from math import lcm
    den = [lcm(*(x.denominator for x in row)) for row in M]
    A = [[x.numerator*(d//x.denominator) for x in row] for row,d in zip(M,den)]
    value = Fraction(det(A),prod(den))
    require(value!=0,'zero determinant')
    p = 1000003
    residue = value.numerator*pow(value.denominator,-1,p)%p
    require(type(expected)==int and residue==expected and residue!=0,'determinant fingerprint')
    print('orbit %2d'%len(orbit(F)), '  dimension',dim(F),'  order bound',m,
          '  matrix size',size,'  residue',residue)

def verify(data):
    normals,witnesses = data
    faces = geometry(normals)
    count = 0
    for A in coeffs:
        for u,v in combinations(A,2):
            require(det([u,v])!=0,'proportional columns')
            count += 1
    print(count,'nonzero two-column minors')
    for sets,*proof in witnesses:
        F = tuple(frozenset(I) for I in sets)
        require([sorted(I) for I in F]==sets and F in faces,'face coverage')
        O = orbit(F)
        require(O<=faces,'unexpected orbit')
        faces -= O
        face_test(F,*proof)
    require(not faces,'missing face')
    require(24*6*1128==162432,'count')
    print('PASS   144 x 1128 = 162432')

if __name__=='__main__':
    default = Path(__file__).resolve().parent/'certificates'/'certificate.json'
    with open(sys.argv[1] if len(sys.argv)>1 else default) as f:
        verify(json.load(f))
