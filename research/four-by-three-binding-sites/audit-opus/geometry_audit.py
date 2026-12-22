"""Independent geometry audit (floating qhull + exact integer re-verification).
 1. mixed volume by inclusion-exclusion over qhull volumes of Minkowski sums
 2. facets of P+N+Q by qhull, normals made integral and re-checked exactly
 3. whole face lattice by closing facets under intersection; f-vector, Euler relation
 4. faces with >=3 terms in every component, their orbits; compare with certificate.json
 5. writes Singular input testing initial systems for torus solutions at a random
    parameter point (all 192 faces, plus all facets), in the original w-variables.
"""
import sys, json, random
from itertools import combinations, permutations, product
from fractions import Fraction
from math import prod, factorial, comb, gcd
from collections import Counter
import numpy as np
from scipy.spatial import ConvexHull
R,C=range(4),range(3)
def ex(I,J): return tuple(((i in I)-(3 in I))*((j in J)-(2 in J)) for i in range(3) for j in range(2))
def supp(a,b): return [(I,J) for I in combinations(R,a) for J in combinations(C,b)]
eqs=[(1,1),(3,2),(3,1),(1,2),(2,1),(2,2)]
S={e:[ex(*t) for t in supp(*e)] for e in eqs}
for k in (0,2,4): assert set(S[eqs[k]])==set(S[eqs[k+1]]) and len(set(S[eqs[k]]))==len(S[eqs[k]])
P,N,Q=(S[eqs[k]] for k in (0,2,4))
def mink(a,b,c):
    pts={(0,)*6}
    for k,X in ((a,P),(b,N),(c,Q)):
        if k: pts={tuple(u+k*v for u,v in zip(p,x)) for p in pts for x in X}
    return np.array(sorted(pts),float)
tot=0
for a,b,c in product(range(3),repeat=3):
    if a+b+c:
        v=ConvexHull(mink(a,b,c)).volume*720
        assert abs(v-round(v))<1e-4,(a,b,c,v)
        tot+=(-1)**(6-a-b-c)*comb(2,a)*comb(2,b)*comb(2,c)*round(v)
print("mixed volume by inclusion-exclusion:",Fraction(tot,720))
hull=ConvexHull(mink(1,1,1)); normals=set()
for eq in hull.equations:
    n=eq[:6]; m=min(abs(x) for x in n if abs(x)>1e-7)
    for s in range(1,61):
        w=n/m*s
        if max(abs(w-np.round(w)))<1e-6: break
    else: raise SystemExit("normal not integral")
    w=[int(x) for x in np.round(w)]; g=gcd(*w); normals.add(tuple(x//g for x in w))
dot=lambda n,x:sum(a*b for a,b in zip(n,x))
def expose(n):
    out=[]
    for X in (P,N,Q):
        h=[dot(n,x) for x in X]; out.append(frozenset(X[i] for i in range(len(X)) if h[i]==max(h)))
    return tuple(out)
def dim(F):
    rows=[]
    for X in F:
        X=sorted(X); rows+= [[a-b for a,b in zip(x,X[0])] for x in X[1:]]
    return int(np.linalg.matrix_rank(np.array(rows))) if rows else 0
facets={expose(n) for n in normals}
assert all(dim(F)==5 for F in facets) and len(facets)==len(normals)
print("facets:",len(facets))
faces=set(facets); todo=list(facets)
while todo:
    F=todo.pop()
    for G in facets:
        U=tuple(x&y for x,y in zip(F,G))
        if all(U) and U not in faces: faces.add(U); todo.append(U)
f=Counter(dim(F) for F in faces); print("f-vector",[f[i] for i in range(6)],"Euler",sum((-1)**i*f[i] for i in range(6)),"(0 expected)")
big=[F for F in faces if min(map(len,F))>=3]; print("faces with >=3 terms everywhere:",len(big),Counter((tuple(map(len,F)),dim(F)) for F in big))
# compare with author certificate (translate their indices)
cert=json.load(open("../certificates/certificate.json"))
def e(i,j): return ex((i,),(j,))
aP=[e(i,j) for i in R for j in C]; aN=[tuple(-x for x in v) for v in aP]
aQ=[ex(I,(j,)) for I in combinations(R,2) for j in C]
orb=set()
def act(F,s,t):
    # linear map with e_ij -> e_{s(i)t(j)}; e_ij (i<3,j<2) is the standard basis
    lin=lambda v: tuple(sum(v[2*i+j]*e(s[i],t[j])[k] for i in range(3) for j in range(2)) for k in range(6))
    return tuple(frozenset(map(lin,X)) for X in F)
for w in cert[1]:
    F=tuple(frozenset(X[i] for i in I) for X,I in zip((aP,aN,aQ),w[0]))
    orb|={act(F,s,t) for s in permutations(R) for t in permutations(C)}
print("certificate orbits == my list:",orb==set(big))
reps=set()
for n in cert[0]: F=expose(n); reps|={act(F,s,t) for s in permutations(R) for t in permutations(C)}
print("certificate facets == my facets:",reps==facets)
# random parameter point, fresh prime, margins generic, W random (no gauge)
p=1073741789; random.seed(20261222)
rnd=lambda:random.randrange(2,p)
g=[rnd() for _ in R];h=[rnd() for _ in C];W=[[rnd() for _ in C] for _ in R]
co=lambda I,J:prod(g[i] for i in I)*prod(h[j] for j in J)*prod(W[i][j] for i in I for j in J)%p
coef={q:{ex(*t):co(*t) for t in supp(*q)} for q in eqs}
bad=0
for k in (0,2,4):
    A,B=coef[eqs[k]],coef[eqs[k+1]]
    bad+=sum((A[u]*B[v]-A[v]*B[u])%p==0 for u,v in combinations(A,2))
print("vanishing 2x2 minors at my point:",bad)
def poly(q,F):
    X=F[eqs.index(q)//2]; m=[min(v[k] for v in X) for k in range(6)]
    return "+".join("*".join([str(coef[q][v])]+[f"x({k})^{v[k]-m[k]}" for k in range(6) if v[k]>m[k]]) for v in sorted(X))
if len(sys.argv)>1:
    with open(sys.argv[1],"w") as o:
        o.write(f"ring R={p},(x(0..5),z),dp; option(redSB); int bad=0; int cnt=0; ideal I;\n")
        L=big+[F for F in facets if min(map(len,F))<3]
        for F in L:
            o.write("I="+",".join(poly(q,F) for q in eqs)+",z*x(0)*x(1)*x(2)*x(3)*x(4)*x(5)-1; I=slimgb(I); cnt++; if(reduce(1,I)!=0){bad++;}\n")
        # positive control: drop the last two equations of one surviving face -> solutions must appear
        F=big[0]; o.write("I="+",".join(poly(q,F) for q in eqs[:3])+",z*x(0)*x(1)*x(2)*x(3)*x(4)*x(5)-1; I=slimgb(I); \"control has solutions:\",reduce(1,I)!=0;\n")
        o.write("\"systems tested:\",cnt,\"with torus solutions:\",bad;\nquit;\n")
