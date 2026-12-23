# Referee's recomputation of 5.2, 5.3 and Lemma 3. Uses ONLY plans in the table of proof.md section 4, only products named in 5.2, and explicit orders from my own reruns when given.
import sys,glob,re
import numpy as np
from fractions import Fraction
import os.path; W=os.path.dirname(os.path.abspath(__file__))+'/../../checks/'
N=60000
TAB={19:[(17,1),(17,3)],23:[(17,1),(17,3),(19,3),(21,3)],25:[(17,1)]+[(a,3) for a in range(17,24,2)],27:[(17,1)]+[(a,3) for a in range(17,26,2)],
 31:[(17,1)]+[(a,3) for a in range(17,30,2)],37:[(17,1)]+[(a,3) for a in range(17,34,2)],243:[(a,38-a) for a in range(17,31)]+[(31,5),(18,6)]}
params=[list(map(int,l.split())) for l in open(W+'joins.txt')]; Q=sorted(z[0]**z[1] for z in params if z[0]**z[1]>=17); assert len(Q)==67==len(set(Q))
base=set(range(17,40))|{41,43,243}
ex=set(); src=sys.argv[1:]
for f in src:
    for l in open(f):
        z=l.split()
        if len(z)>1 and z[1]=='FAIL': raise SystemExit('fail '+l)
        ex.add(int(z[0]))
print('explicit orders',len(ex),'min',min(ex),'max',max(ex),'missing 408..4487:',[n for n in range(408,4488) if n not in ex])
def runs(b):
    o=[]
    for n in b:
        if o and o[-1][1]==n-1:o[-1][1]=n
        else:o.append([n,n])
    return o
def close(ex,designs):
    K=np.zeros(N+1,bool); K[list(base|ex)]=True
    for t,f,q in designs:
        assert K[t],('t not in K',t); before=K[:t+1].copy()
        r=np.flatnonzero(K[:t+1]); r=r[r>=17]
        S=[np.zeros(N+1,bool)]; S[0][0]=True
        for (a,e) in sorted(TAB[f],key=lambda z:z[1]):
            if q>1 and a+e>q+1: continue
            while len(S)<=e:
                s=np.zeros(N+1,bool)
                for x in r: s[x:]|=S[-1][:N+1-x]
                S.append(s)
            K[a*t:]|=S[e][:N+1-a*t]
        assert (K[:t+1]==before).all()
    return K
P52=[(243,243,1),(361,19,19),(391,23,17),(437,23,19),(475,25,19),(529,23,23),(625,25,25),(729,27,27),(961,31,31),(1369,37,37)]
for t,f,q in P52: assert t==f*q and (q==1 or q in Q)
K=close(ex,P52); miss=[n for n in range(17,N+1) if not K[n]]; print('missing 17..60000:',runs(miss),len(miss))
K2=close({n for n in ex if n>4487 or n<=4487 and n!=4486},P52)
need=[]  # which explicit orders matter: not reached without themselves
K3=close({n for n in ex if n<=1369},P52); print('explicit orders above 1369 that no plan reaches:',len([n for n in ex if n>1369 and not K3[n]]),'largest',max(n for n in ex if n>1369 and not K3[n]))
print('4486 reached by plan:',bool(K3[4486]))
# 5.3
def cp(D):  # largest even c'<=min(c,36), c=min(37,smallest factor)+1
    c=min(37,min(D))+1; return min(c,36)//2*2
Ds=[((q,),q) for q in Q if q>=37]+[((25,25),625),((27,27),729),((31,31),961),((37,37),1369)]; Ds.sort(key=lambda z:z[1])
print('c\' :',{d:cp(D) for D,d in Ds if len(D)>1},set(cp(D) for D,d in Ds if len(D)==1))
worst=max((Fraction(17*d2,cp(D)*d),d,d2) for (D,d),(D2,d2) in zip(Ds,Ds[1:])); print('worst ratio',float(worst[0]),worst[1:])
for (D,d),(D2,d2) in zip(Ds,Ds[1:]): assert 17*d2<cp(D)*d and 37*cp(D)*d+1>=17*37*d2+424
assert (17*37*37+424)==23697 and 23697<=60000 and 37*37>=1272
# Lemma 3 interval arithmetic for every c' and boundary t
for c in range(18,37,2):
    for t in (1272,1273,1369,5000):
        I=[(17*t+424,18*t)]+[(a*t+1272,(a+3)*t) for a in range(17,c-2,2)]; I.sort(); e=I[0][0]-1
        for lo,hi in I: assert lo<=e+1,(c,t); e=max(e,hi)
        assert e==c*t and all((a,3) in TAB[37] for a in range(17,c-2,2))
# every t used from 60000 on: t<n is trivial (n>=17t+424). t itself >=424 and in K by induction.
print('5.3 ok')
K4=close(ex,P52+[(37*41,37,41),(37*43,37,43),(37*47,37,47)]); print('with 37*41, 37*43, 37*47 added: missing',runs([n for n in range(17,N+1) if not K4[n]]),sum(1 for n in range(17,N+1) if not K4[n]))
# without the plan (18,6) and with nothing explicit above 1369 as a cross-check of "largest order a plan does not give"
