"""Bounded chambers of the split arrangement, two ways, random integer rank-r K.
(a) Zaslavsky: (-1)^d sum over consistent subsets (-1)^|I|, consistency by exact rank (mod a 61-bit prime).
(b) number of complex critical points of prod(ell^c) with random weights over F_p (msolve), i.e. the
    solutions of (4); needs MSOLVE."""
import random, os, subprocess, re, tempfile, sys
from math import comb
from itertools import combinations
from gb_count import std_count, MS
P=2**61-1; Q=1073741827
def rank(M):
    M=[[x%P for x in r] for r in M]; rk=0
    if not M: return 0
    for c in range(len(M[0])):
        pv=next((i for i in range(rk,len(M)) if M[i][c]),None)
        if pv is None: continue
        M[rk],M[pv]=M[pv],M[rk]; inv=pow(M[rk][c],-1,P)
        for i in range(rk+1,len(M)):
            if M[i][c]:
                f=M[i][c]*inv%P; M[i]=[(a-f*b)%P for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
def forms(p,q,r,R,m):
    V=[[R.randrange(1,m) for _ in range(r)] for _ in range(p+q)]
    K=lambda i,j:sum(a*b for a,b in zip(V[i],V[j]))
    d=p-1   # row = (linear part on free coords 1..p-1, constant = coefficient of x_h=1)
    return [[int(a==b) for b in range(d)]+[0] for a in range(d)]+[[K(i,p+j) for i in range(1,p)]+[K(0,p+j)] for j in range(q)]
def zas(p,q,r,R):
    F=forms(p,q,r,R,10**9); s=0
    for k in range(len(F)+1):
        for I in combinations(F,k):
            if rank([f[:-1] for f in I])==rank(I): s+=(-1)**k
    return (-1)**(p-1)*s
def crit(p,q,r,R):
    if p==1: return 1
    F=forms(p,q,r,R,Q); d=p-1; w=[R.randrange(1,Q) for _ in F]
    X=[f"x{i}" for i in range(d)]; Y=[f"y{i}" for i in range(len(F))]
    eq=[f"y{l}*("+"+".join(f"{f[i]%Q}*{X[i]}" for i in range(d))+f"+{f[-1]%Q})-1" for l,f in enumerate(F)]
    # expand by hand: msolve does not accept brackets
    eq=["+".join(f"{f[i]%Q}*y{l}*{X[i]}" for i in range(d) if f[i]%Q)+(f"+{f[-1]%Q}*y{l}" if f[-1]%Q else "")+"-1" for l,f in enumerate(F)]
    eq+=["+".join(f"{w[l]*f[i]%Q}*y{l}" for l,f in enumerate(F) if f[i]%Q) for i in range(d)]
    vs=X+Y; D=tempfile.mkdtemp(); 
    open(D+"/i","w").write(",".join(vs)+f"\n{Q}\n"+",\n".join(eq)+"\n")
    subprocess.run([MS,"-g","1","-f",D+"/i","-o",D+"/o"],check=True)
    t="".join(l for l in open(D+"/o").read().splitlines() if l[0]!="#"); t=t[t.index("[")+1:t.rindex("]")]
    L=[]
    for mon in t.split(","):
        e=[0]*len(vs)
        for g in re.findall(r"([xy]\d+)(?:\^(\d+))?",mon): e[vs.index(g[0])]+=int(g[1] or 1)
        L.append(e)
    return std_count(vs,L)[0]
R=random.Random(5); bad=0; N=0
for p in range(1,6):
    for q in range(1,6):
        for r in range(1,6):
            D=sum(comb(p-1,j)*comb(q-1,j) for j in range(r)); a=zas(p,q,r,R); c=crit(p,q,r,R); N+=1
            if not a==c==D: bad+=1; print("DIFF",p,q,r,D,a,c)
print("cases",N,"mismatches",bad)
