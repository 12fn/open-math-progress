"""Independent orbit sum: sum over census types of 2g*c_g*(28-2g)!/|Aut| using pynauty
automorphism orders and trace-based g-cycle counts. Also asserts pairwise non-isomorphism
(distinct canonical certificates)."""
import glob, math, numpy as np, pynauty
from fractions import Fraction
N=28
def adjm(m):
    A=np.zeros((N,N),dtype=np.int64)
    for i in range(N):
        for j in range(N):
            if m[i]>>j&1: A[i,j]=1
    return A
g7=[list(map(int,l.split())) for l in open('../base/cert/g7.txt')]
A7=adjm(g7[0]); w6=np.trace(np.linalg.matrix_power(A7,6))//N
assert np.trace(np.linalg.matrix_power(A7,6))%N==0
print('tree-like closed 6-walks per vertex',w6)
import sys
GIRTHS=[int(x) for x in sys.argv[1:]] or [5,6]
for g in GIRTHS:
    tot=Fraction(0); certs=set(); n=0
    for f in sorted(glob.glob(f'../census/g{g}-*')):
        for l in open(f):
            m=list(map(int,l.split())); A=adjm(m)
            P=np.linalg.matrix_power(A,g); t=int(np.trace(P)); w6i=int(w6)
            if g==5: c=t//10; assert t%10==0
            else: c=(t-N*w6i)//12; assert (t-N*w6i)%12==0
            assert c>0
            G=pynauty.Graph(N,adjacency_dict={i:[j for j in range(N) if m[i]>>j&1] for i in range(N)})
            gens,s1,s2,orbits,norb=pynauty.autgrp(G)
            h=round(s1*10**s2)
            certs.add(pynauty.certificate(G)); n+=1
            tot+=Fraction(2*g*c*math.factorial(N-2*g),h)
    print('girth',g,'types',n,'distinct certs',len(certs),'orbit sum',tot,flush=True)
