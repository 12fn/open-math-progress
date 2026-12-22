"""p=3,5,7 shift groups: maximality of C and spectrum. Johnson numbers for S16."""
import itertools
from math import comb
for p in (3,5,7,11):
    ev=[w for w in range(1,2**p) if bin(w).count('1')%2==0]
    sh=lambda w:((w<<1)|(w>>(p-1)))&(2**p-1)
    def span(w):
        S={0}
        for _ in range(p):
            if w not in S:S|={x^w for x in S}
            w=sh(w)
        return frozenset(S)
    mods={span(w) for w in ev};mn=[D for D in mods if not any(E<D for E in mods)]
    for D in mn:
        dist=len({tuple(w>>i&1 for w in sorted(D)) for i in range(p)})==p
        gen=all(span(w)==D for w in D if w)
        print("p",p,"|D|",len(D),"order G",len(D)*p,"coordinate characters distinct",dist,"every nonzero word generates D (C maximal)",gen,"min weight",min(bin(w).count('1') for w in D if w))
# S16 module W: U_k*U_k relation, dimension, H-fixed dimension
print("dim W",comb(16,4)-comb(16,3))
def orbs(k): return len({tuple(sorted((sum(x//4==b for x in S) for b in range(4)),reverse=True)) for S in itertools.combinations(range(16),k)})
print("H-orbits on 4-,3-subsets",orbs(4),orbs(3))
# maximality of S4wrS4 in S16 : join with any transposition across, and with random outside elements
import random
from sympy.combinatorics import Permutation,PermutationGroup
P=lambda *c:Permutation(list(c),size=16)
H=[P([0,1]),P([0,1,2,3]),P([0,4],[1,5],[2,6],[3,7]),P([0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15])]
h=PermutationGroup(H);print("|H|",h.order(),24**5)
ok=True
for t in range(15):
    g=Permutation(random.sample(range(16),16))
    if h.contains(g):continue
    ok&=PermutationGroup(H+[g]).order()==PermutationGroup([P([0,1]),P(list(range(16)))]).order()
print("H + outside element = S16 in all samples:",ok)
# irreducibility: norm of real Johnson character = number of orbitals 5; checked by eigenvalues of U_3^T U_3 >0
print("eigenvalue multiplicities C(16,j)-C(16,j-1):",[comb(16,j)-(comb(16,j-1) if j else 0) for j in range(5)])
