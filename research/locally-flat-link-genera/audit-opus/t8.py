"""Second confirmation of the two table anomalies; smooth upper endpoints vs LinkInfo."""
from t3 import *
import csv,random,itertools
def s_reduce_arf(V):
    # Arf of proper link from mod-2 quadratic form x^T V x on Z2^n / radical: Arf via symplectic reduction
    n=len(V);q=lambda x:sum(V[i][j]&1 for i in range(n) if x>>i&1 for j in range(n) if x>>j&1)&1
    def b(x,y):return (q(x^y)^q(x)^q(y))
    B=[1<<i for i in range(n)];arf=0;rad=[]
    while B:
        x=B.pop();k=next((i for i,y in enumerate(B) if b(x,y)),None)
        if k is None:rad.append(q(x));continue
        y=B.pop(k);arf^=q(x)&q(y)
        B=[z^(x if b(z,y) else 0)^(y if b(z,x) else 0) for z in B]
    return arf,rad
# calibrate: this gives the fused-knot Arf for proper links
bad=0;n=0
for m,r in R.items():
    if n>=400 and m not in('L10a165{0,0,0}','L11n459{1,1,1}'):continue
    try:p=PD(r);nb,w=J(r['braid_notation']);a,rad=s_reduce_arf(braidV(nb,w))
    except Exception:continue
    if any(rad):continue
    n+=1;f=p.fuse_arf();bad+=f!=a
    if m.startswith(('L10a165{0,0,0','L11n459{1,1,1')):print(m,'braid F2 Arf',a,'radical q',rad,'fused',f)
    for f_ in('seifert_matrix',):
        if m.startswith('L10a165{0,0,0') and r.get(f_):
            W=J(r[f_]);print(' workbook V: Arf',s_reduce_arf(W),'sig',inertia(sym(W)))
print('proper rows compared',n,'disagreements',bad)
print({k:R['L10a165{0,0,0}'].get(k) for k in R['L10a165{0,0,0}'] if any(s in k for s in('genus','arf','linking','signature','splitting'))})

import re
c=[0,0,0];low=[]
for r in csv.DictReader(open('../results.csv')):
    lo,hi=map(int,re.findall(r'\d+',r['prior_smooth']))if '[' in r['prior_smooth'] else (int(r['prior_smooth']),)*2
    v=list(map(int,re.findall(r'\d+',r['smooth'])));up=v[-1]
    c[(up>hi)-(up<hi)+1]+=1
    if up!=hi or v[0]<lo:low.append((r['name'],r['prior_smooth'],r['smooth']))
print('smooth upper below/equal/above LinkInfo upper',c,low)
