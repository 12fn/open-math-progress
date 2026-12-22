# Exact integer refutation of CONJECTURES.md from the sweep's OWN certified cells (plus 4-digit cross-check by ball arithmetic).
from math import comb
Q=10**32
a={r:v for r,v in (map(int,s.split()) for s in open('copy/switches.txt'))}
t={l:a[l]-(2*l+1)*Q for l in range(3,204)}       # t_l < Q d_l < t_l+1
for k in range(0,32):
    neg=[];amb=[]
    for l in range(3,204-k):
        v=sum((-1)**j*comb(k,j)*t[l+j] for j in range(k+1))
        if abs(v)<=2**k: amb.append(l)           # |error| < 2^k rigorously
        elif v<0: neg.append(l)
    runs=[]
    for l in neg:
        if runs and runs[-1][1]==l-1: runs[-1][1]=l
        else: runs.append([l,l])
    print(k,'negative runs',runs,'ambiguous',amb[:3])
