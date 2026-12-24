"""Theorem T: exact fractions. det(I-M) from matrices built step by step (not from the closed form), against (T.2), and the sign at the threshold (T.1)."""
import sys
if not __debug__: sys.exit("run without -O")
from fractions import Fraction as Fr
import random
def det3(m): return sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))
rnd=random.Random(3); neg=pos=0
for _ in range(20000):
    e=Fr(rnd.randint(1,999),1000); B=Fr(rnd.randint(1,10**4),rnd.randint(1,1000)); K=Fr(rnd.randint(1,999),1000)
    # periodic p of e_0 alone: fixed point of the affine two-step map
    f2=lambda p:(1-e)*((1-e)*p+e*(1+2*B))+e
    pe=f2(Fr(0))/(1-(f2(Fr(1))-f2(Fr(0)))); po=(1-e)*pe+e*(1+2*B); assert (1-e)*po+e==pe
    def step(P,Q,Pm,Qm,ph,bt,phm,btm): return (1-e+e*ph)*P+e*K*btm*Qm, (1-e+e*bt)*Q+e*K*phm*Pm
    cols=[]
    for u in ((1,0,0),(0,1,0),(0,0,1)):
        P,Q,W=map(Fr,u)
        P1,Q1=step(P,Q,W,Fr(7),1/pe,2*B/pe,1/po,Fr(0)); P2,Q2=step(P1,Q1,P,Q,1/po,Fr(0),1/pe,2*B/pe); cols.append((P2,Q2,P1))
    M=[[cols[j][i] for j in range(3)] for i in range(3)]; D=det3([[(i==j)-M[i][j] for j in range(3)] for i in range(3)])
    X=2*B*(1-e)+2-e; Y=2*B*(1-e+e*e)+2-e; assert X<Y and D==2*B*e*e/(pe*pe*po)*(X-K*K*Y); assert (D<0)==(K*K*Y>X)
    neg+=D<0; pos+=D>=0
assert neg>1000 and pos>1000 and neg+pos==20000
print("20000 exact cases, determinant negative (the worse path can invade):",neg,", not negative:",pos)
print("ALL OK")
