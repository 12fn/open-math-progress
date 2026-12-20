# Per-partition unsigned check of cycles.tsv via C_1(mu)=|C_mu| Int_0^1 prod((1-s)^a-(-s)^a) ds
from fractions import Fraction
from math import factorial
from collections import Counter
def pmul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
from math import comb
def f(a): # coefficients of (1-s)^a - (-s)^a
    c=[comb(a,i)*(-1)**i for i in range(a+1)]; c[a]-=(-1)**a; return c
bad=0; cnt=0
for line in list(open("../certificates/cycles.tsv"))[1:]:
    n,parts,u,s=line.split("\t"); n=int(n)
    if n>22: continue
    p=list(map(int,parts.split(",")))
    poly=[1]
    for a in p: poly=pmul(poly,f(a))
    integ=sum(Fraction(c,i+1) for i,c in enumerate(poly))
    z=1
    for a,m in Counter(p).items(): z*=a**m*factorial(m)
    val=Fraction(factorial(n),z)*integ
    cnt+=1
    if val!=int(u): bad+=1; print("MISMATCH",line)
print("partitions checked",cnt,"mismatches",bad)
