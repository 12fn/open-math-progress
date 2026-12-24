"""First certificate for Theorem J (proof.md, section 12): the numbers (N1) to (N4) and the three pairs of step 1.
Exact fractions; (N4) by cells and monotonicity. The asserts carry the proof."""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
RA,RB,p,t0,T1=F(3169,1000),F(2602,1250),F(6,5),F(7422,10000),F(8056,10000)
assert RB==F(20816,10000)
def L(c,y):                      # mean number in M/M/c by the Erlang-B recursion
    assert 0<=y<c
    B=F(1)
    for k in range(1,c+1): B=y*B/(k+y*B)
    P=B/(1-(y/c)*(1-B)); return y+P*y/(c-y)
def D(c,y): return L(c,y)-L(c+1,y)
nu=L(3,RA*t0)+p*L(2,RB*t0)
out=[]
# (N1)
m=nu-L(4,RA)-p*L(3,RB); assert m>0; out.append(("nu - L4(RA) - p L3(RB)",m))
# (N2): T1 is an upper end for the rate when all heavy centres have 3 servers; loads stay below the poles
m=L(3,RA*T1)+p*L(3,RB*T1)-nu; assert m>0; out.append(("population at T1 minus nu",m))
assert RA*T1<3 and RB*T1<2 and T1<1
# (N3)
m=D(1,t0)-D(2,RB*t0); assert m>0; out.append(("D1(t0)-D2(RB t0)",m))
m=D(1,t0)-D(3,RA*t0); assert m>0; out.append(("D1(t0)-D3(RA t0)",m))
# (N4) D2(RB z) > D3(RA z) on [t0,T1]: on [u,v] the difference is >= L2(RB u)-L3(RB v)-L3(RA v)+L4(RA u)
cells=0; low=None; st=[(t0,T1)]
while st:
    u,v=st.pop()
    g=L(2,RB*u)-L(3,RB*v)-L(3,RA*v)+L(4,RA*u)
    if g>0: cells+=1; low=g if low is None else min(low,g)
    else:
        assert v-u>F(1,10**7),"cell too small"
        m=F(round((u+v)/2*10**9),10**9); st+=[(u,m),(m,v)]
out.append((f"(N4) {cells} cells, least certified gap",low))
# order lemmas: W/R nondecreasing for all s
def f(r,c,n):
    a=[F(1)]
    for k in range(1,n+1): a.append(a[-1]*r/min(k,c))
    return a
def conv(a,b): return [sum(a[i]*b[s-i] for i in range(s+1)) for s in range(len(a))]
S=80
assert f(F(6),2,4)==[1,6,18,54,162] and f(F(6),3,4)==[1,6,18,36,72]
for name,(wa,wb),(ra,rb) in (("A1->2 before B2->3",(1,3),(2,2)),("A2->3 before B2->3",(2,3),(3,2)),("B1->2 before A3->4",(4,1),(3,2))):
    W=conv(f(RA,wa,S+1),f(RB,wb,S+1)); R=conv(f(RA,ra,S+1),f(RB,rb,S+1))
    grow=max(RA/wa,RB/wb)        # limit, hence infimum, of W_{s+1}/W_s
    s0=next(s for s in range(S) if R[s+1]<=grow*R[s])
    assert all(W[s+1]*R[s]>=W[s]*R[s+1] for s in range(s0))
    first=next(s for s in range(S) if W[s+1]*R[s]>W[s]*R[s+1])
    out.append((name+f": tail from s0={s0}, first strict step s={first}; growth gap",grow-max(RA/ra,RB/rb))); assert out[-1][1]>0
for a,b in out: print(f"{a}: {float(b):.6f}")
assert 1-3/RA==F(169,3169), "the limit of the loss"
print("nu =",float(nu)," loss 1-3/RA =",1-3/RA,float(1-3/RA))
assert [f"{float(b):.6f}" for a,b in out]==["0.001581","0.003050","0.000936","0.150874","0.000020","1.584500","0.528167","1.025267"],"the printed numbers"
assert cells==92,"cells"; print("CHECK PASSED")
