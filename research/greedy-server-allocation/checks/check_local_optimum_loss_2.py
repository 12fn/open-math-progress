"""Second program for the example with N = 26 in section 16 of proof.md: from the definition, no convolutions. Sums the product weights over all states
(one centre conditioned at a time, integers), TH = E min(n_i,c_i)/r_i, required equal for all four centres."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from fractions import Fraction as Q
N=26; r=[Q(3911,12500),Q(999653,10**6),Q(999653,10**6),Q(2905753,500000)]
def TH(c):
    w=[]
    for ri,ci in zip(r,c):
        v=[Q(1)]
        for n in range(1,N+1): v.append(v[-1]*ri/min(n,ci))
        w.append(v)
    # common denominators, so that the loop is in integers
    D=[1]*4; W=[]
    from math import lcm
    for i in range(4):
        D[i]=lcm(*[q.denominator for q in w[i]]); W.append([int(q*D[i]) for q in w[i]])
    Z=0; b=[0]*4
    for i in range(N+1):
        for j in range(N+1-i):
            wij=W[0][i]*W[1][j]
            for k in range(N+1-i-j):
                h=N-i-j-k; p=wij*W[2][k]*W[3][h]; Z+=p
                b[0]+=p*min(i,c[0]); b[1]+=p*min(j,c[1]); b[2]+=p*min(k,c[2]); b[3]+=p*min(h,c[3])
    T=[Q(b[m],Z)/r[m] for m in range(4)]; assert T[0]==T[1]==T[2]==T[3]
    return T[0]
c=(1,4,4,15); t=TH(c); best=TH((2,3,3,16)); m=[]
for i in range(4):
    for j in range(4):
        if i!=j and c[j]>1: u=list(c); u[i]+=1; u[j]-=1; m.append(TH(u)/t-1)
assert len(m)==9 and max(m)<0 and 1-t/best>Q(18,10**4)
assert "%.8f %.4e"%(1-t/best,max(m))=="0.00180243 -1.0913e-07"
print("loss %.8f"%(1-t/best),"best single move %.4e"%max(m),"; 9 single moves"); print("CHECK PASSED")
