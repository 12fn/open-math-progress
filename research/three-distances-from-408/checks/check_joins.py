#!/usr/bin/env python3
"""The 67 joins of proof.md, Section 2: conditions of Lemma 1, the six maps in (2), and one cycle. Then the table of the 12-cut switch (Section 3)."""
import os,sys
from collections import Counter
from check_plans import Field,join,orbit,need,HERE
Q=[17,19,23,25,27,29,31,37,41,43,47,49,53,59,61,67,71,73,79,81,83,89,97,101,103,107,109,113,121,125,127,131,137,139,149,151,157,163,167,169,173,179,181,191,193,197,199,211,223,227,229,233,239,241,243,257,269,271,281,283,293,307,311,331,359,373,379]
done=[]
for l in open(os.path.join(HERE,"joins.txt")):        # p e, low coefficients of the polynomial, six directions, seven parameters
    z=list(map(int,l.split())); p,e=z[:2]; q=p**e; F=Field(p,z[2:2+e]); d=z[2+e:8+e]; par=z[8+e:]
    need(len(set(d))==6 and all(0<=s<q for s in d),"directions")
    al,be,ga,a,b,c1,c2=par; A,M=F.add,F.mul; sq=set(M[range(1,q),range(1,q)].tolist())
    ka=F.sub(F.sub(A[al,ga],be),M[M[ga,be],F.inv[al]])
    need(al and be and ga and al!=be and A[al,ga] and int(M[a,b]) in sq and int(M[A[a,ka],A[b,ka]]) in sq,"conditions of Lemma 1")
    orbit(join(F,d,par)); done.append(q)
need(done==Q,"list of orders")
print("all",len(done),"joins pass (conditions of Lemma 1, six bijections, one cycle)")
img=[3,6,9,0,7,10,1,4,11,2,5,8]
L=[list(range(12)),[0,1,2,1,3,0,2,1,3,0,3,2],[0,1,2,2,0,3,0,3,1,1,2,3]]
R=[[0,1,2,0,3,4,1,3,5,2,4,5],[0,1,2,3,1,2,3,0,2,3,0,1],[0,0,0,1,1,1,2,2,2,3,3,3]]
for a in range(3):
    for b in range(a+1): need(Counter((L[a][i],R[b][i]) for i in range(12))==Counter((L[a][i],R[b][img[i]]) for i in range(12)),"switch table")
print("the table of the 12-cut switch satisfies (1)")
