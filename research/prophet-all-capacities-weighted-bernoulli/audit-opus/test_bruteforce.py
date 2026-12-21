import random, sys
from fractions import Fraction as Fr
from my_dp import *
RHO={1:0.5,2:0.62690128124715,3:0.68523537308737,4:0.72157438228418}
random.seed(11)
def rfr():
    return random.choice([Fr(0),Fr(1)]+[Fr(random.randint(1,15),16)]*6)
# 1. enum vs layer
bad=0
for _ in range(300):
    n=random.randint(1,8); k=random.randint(1,4)
    offs=[(Fr(random.randint(0,6)),rfr()) for _ in range(n)]
    if prophet_enum(offs,k)!=prophet_layer(offs,k): bad+=1
print("enum vs layer mismatches:",bad)
# 2. sorting claim exact
bad=0; tot=0
for _ in range(600):
    n=random.randint(2,6); k=random.randint(1,4)
    offs=[(Fr(random.randint(0,5)),rfr()) for _ in range(n)]
    for kk in range(1,k+1):
        mn=min(online(list(pm),kk) for pm in permutations(offs))
        s=online(sorted(offs,key=lambda o:o[0]),kk)
        tot+=1
        if mn!=s: bad+=1; print("SORT FAIL",offs,kk,mn,s)
print("sorting checks",tot,"failures",bad)
# 3. random worst-order ratio vs rho
mins={}
for _ in range(1500):
    n=random.randint(1,6); k=random.randint(1,4)
    offs=[(Fr(random.choice([1,2,3,5,8,13,40,200])),rfr()) for _ in range(n)]
    P=prophet_layer(offs,k)
    if P==0: continue
    r,_,_=worst_order_ratio(offs,k)
    mins[k]=min(mins.get(k,9),float(r))
    if float(r)<RHO[k]-1e-12: print("BELOW",k,offs,float(r))
print("random min ratios",mins)
