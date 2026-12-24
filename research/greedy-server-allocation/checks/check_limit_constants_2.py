"""Second program for the constants of Theorems D and E and the equal-workload ratios; shares no code with the first.
Mean queue contents by stepping the birth-death law on 80-digit decimals up to 4000 states (positive terms; the tail
and rounding are far below the 1e-9 margins asserted).  Ratios: integer weights built downwards from the balance equations."""
import sys
from decimal import Decimal as D,getcontext
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
getcontext().prec=80
def mean(num,den,c):
    a=D(num)/D(den); w=D(1); tot=D(1); m=D(0)
    for n in range(1,4001): w=w*a/min(n,c); tot+=w; m+=n*w
    assert w*4000*4000<D(10)**-40*tot or a/c>D('.79') and w*10**8<D(10)**-20*tot
    return m/tot
l1,l2=mean(27,35,1),mean(27,35,2); h3,h4=mean(171,70,3),mean(171,70,4); top=mean(19,6,4)
assert h3-top>D('0.0066') and (l1-l2)-(h3-h4)>D('0.0005')
assert ["%.7f"%x for x in (h3,top,l1-l2,h3-h4)]==["5.3831227","5.3764237","2.4687425","2.4682278"]
print("nu %.7f, L_4(19/6) %.7f, gain of the light centre %.7f, of a heavy one %.7f"%(h3,top,l1-l2,h3-h4))
assert abs(mean(1,2,1)-mean(1,2,2)-D(7)/15)<D(10)**-50
def seq(c,S):                         # downwards from n=S: w(n-1)=w(n) min(n,c), then divide by w(0)
    w=[1]
    for n in range(S,0,-1): w.append(w[-1]*min(n,c))
    w.reverse(); return w
S=70; w={c:seq(c,S) for c in range(1,14)}
def ratio(a,b,s):                     # (f_a*f_{b+1})_s/(f_{a+1}*f_b)_s; the constants w(0) do not depend on s
    return F(sum(w[a][i]*w[b+1][s-i] for i in range(s+1)),sum(w[a+1][i]*w[b][s-i] for i in range(s+1)))
pairs=0
for a in range(1,12):
    for b in range(a+1,13):
        r=[ratio(a,b,s) for s in range(S+1)]; assert all(x<=y for x,y in zip(r,r[1:])) and r[0]<r[-1]; pairs+=1
assert pairs==66
print("equal workloads: ratio nondecreasing for the",pairs,"pairs 1<=a<b<=12, s<=",S)
print("CHECK PASSED")
