"""Program B. Works from the definition: explicit vectors, exact rational rank of every subset
(a circuit = dependent set all of whose one-point deletions are independent). Shares no code with small_matroids.py / counterexamples_relations.py.
Part 1: counterexamples to the conjectured minimum. Part 2: F7 examples (rank over GF(2) for F7, rational for lines, added).
Part 3: random rational vector sets against Theorems 1 and 2."""
import sys, random
if not __debug__: sys.exit('refusing to run under -O')
from fractions import Fraction
from itertools import combinations
from math import comb
def rank(rows,p=None):
    rows=[[Fraction(x) if p is None else x%p for x in r] for r in rows]; rk=0
    for c in range(len(rows[0]) if rows else 0):
        piv=next((i for i in range(rk,len(rows)) if rows[i][c]!=0),None)
        if piv is None: continue
        rows[rk],rows[piv]=rows[piv],rows[rk]
        inv=1/rows[rk][c] if p is None else pow(rows[rk][c],-1,p)
        for i in range(rk+1,len(rows)):
            if rows[i][c]!=0:
                f=rows[i][c]*inv
                rows[i]=[(x-f*y) if p is None else (x-f*y)%p for x,y in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def circuits(m,rk):
    """rk: rank function on sorted tuples of 0..m-1; all subsets up to size r+1 (larger ones cannot be circuits)."""
    r=rk(tuple(range(m))); R={():0}
    for k in range(1,r+2):
        for S in combinations(range(m),k): R[S]=rk(S)
    simple=all(R[S]==len(S) for S in R if len(S)<=2)
    n=sum(1 for S in R if S and R[S]<len(S) and all(R[S[:i]+S[i+1:]]==len(S)-1 for i in range(len(S))))
    return r,simple,n
def dsum(blocks):
    n=sum(len(b[0]) for b in blocks); out=[]; o=0
    for b in blocks:
        out+=[[0]*o+list(v)+[0]*(n-o-len(v)) for v in b]; o+=len(b[0])
    return out
line=lambda k:[(1,0),(0,1)]+[(1,i) for i in range(1,k-1)]
K4=[(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(0,1,-1),(1,0,-1)]
P=lambda v:[(1,0,0),(0,1,0)]+[(1,i,0) for i in range(1,v-3)]+[(0,0,1),(0,1,1)]
def conj_vectors(n,m):
    t=n//2; M=m-2*(n%2); s=[M//t+(i<M%t) for i in range(t)]
    if n%2==0: return dsum([line(k) for k in s])
    return dsum([line(k) for k in s[:-1]]+[P(s[-1]+2)])
def count(V):
    r,s,c=circuits(len(V),lambda S:rank([V[i] for i in S])); assert s; return r,len(V),c
print('n m : K4+lines, conjectured configuration')
for sizes,want in [((),(7,8)),((4,),(11,12)),((5,),(17,18)),((4,4),(15,16)),((4,5),(21,22)),((5,5),(27,28))]:
    A=count(dsum([K4]+[line(k) for k in sizes])); B=count(conj_vectors(A[0],A[1]))
    assert A[:2]==B[:2]==(3+2*len(sizes),6+sum(sizes)); assert (A[2],B[2])==want; print(A[0],A[1],':',A[2],B[2],flush=True)
print('second real minimiser at q=5: two 4-point lines sharing a point')
D=[(1,0,0),(0,1,0),(1,1,0),(1,2,0),(0,0,1),(1,0,1),(1,0,2)]
assert count(D)==(3,7,17)==count(conj_vectors(3,7))
assert count(dsum([line(3),line(3),line(4)]))==(6,10,6)==count(dsum([P(5),P(5)]))
F7=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1),(1,1,1)]
print('F7+lines, conjectured configuration')
for sizes,want in [((),(14,17)),((5,),(24,27)),((6,),(34,37)),((7,),(49,51))]:
    L=dsum([line(k) for k in sizes]) if sizes else []
    def rk(S): return rank([F7[i] for i in S if i<7],2)+rank([L[i-7] for i in S if i>=7])
    r,s,c=circuits(7+len(L),rk); assert s and r==3+2*len(sizes)
    B=count(conj_vectors(r,7+len(L))); assert (c,B[2])==want; print(r,7+len(L),':',c,B[2],flush=True)
S=lambda q,r,m,c:c-comb(q,2)*m+comb(q+1,3)*r
rng=random.Random(5); done=0; tight=[None]*30
while done<4000:
    n=rng.choice([3,3,4,4,5,5]); m=rng.randint(n,{3:11,4:10,5:10}[n]); V=[]; B=[[int(i==j) for j in range(n)] for i in range(n)]; V=B[:]
    while len(V)<m:      # combinations of two or three earlier vectors, so many small dependencies
        a=rng.sample(V,min(len(V),rng.choice([2,2,2,3]))); w=[sum(cc*x for cc,x in zip(co,col)) for co in [[rng.choice([1,1,-1,2]) for _ in a]] for col in zip(*a)]
        if any(w) and all(rank([w,v])==2 for v in V): V.append(w)
    r,mm,c=count(V); assert r==n
    for q in range(1,16):
        x=S(q,r,mm,c); assert x>=0
        if n%2 and q>=2: assert x>=comb(q,3)-q+2-(q==4)
    done+=1
print('random rational vector sets:',done); print('ALL CHECKS PASSED')
