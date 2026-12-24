"""Smallest strictly positive prior violating (M) for which the rule, started from it, fails FOR EVERY CHOICE IN TIES
(least total weight, entries <= 5, W(empty)=W(all)=1, n <= 3). Own solver: goal k wins, walks all histories, exact integers."""
import sys,itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
if len(sys.argv)!=1: sys.exit("usage: three_arm_examples.py (no arguments)")
from fractions import Fraction as F
def bad(W): a=sorted((W[1]*W[6],W[2]*W[5],W[4]*W[3])); return a[0]<a[1]
def run(W,a,b,D,n,k,mode):
    if n==0: return sum(W)*(k<=0)
    p=[sum(W[K] for K in range(8) if K>>i&1) for i in range(3)]; vals=[]
    for i in range(3):
        if mode!="best" and p[i]<max(p): continue
        win=[W[K]*(a if K>>i&1 else b) for K in range(8)]; los=[W[K]*(D-(a if K>>i&1 else b)) for K in range(8)]
        vals.append(run(win,a,b,D,n-1,k-1,mode)+run(los,a,b,D,n-1,k,mode))
    return max(vals)         # mode "rule": the luckiest choice in ties
found=None; tried=0
for tot in range(8,22):
    for w in itertools.product((1,2,3,4,5),repeat=6):
        if sum(w)+2!=tot: continue
        W=[1,*w,1]
        if not bad(W): continue
        for a,b,D in ((1,0,1),(1,0,2),(2,1,2),(2,1,3)):
            for n in (2,3):
                for k in range(1,n+1):
                    tried+=1; B=run(W,a,b,D,n,k,"best"); R=run(W,a,b,D,n,k,"rule")
                    if R<B: found=(W,(a,b,D),n,k,F(B,sum(W)*D**n),F(R,sum(W)*D**n)); break
                if found: break
            if found: break
        if found: break
    if found: break
print("W by bit mask",found[0],"law",found[1],"n,k",found[2:4],"best",found[4],"rule",found[5],"| games tried",tried)
assert found==([1,1,2,3,2,3,1,1],(1,0,1),2,1,F(12,14),F(11,14)),"not the example of the page"
assert tried==7861,"count"; print("pass")
