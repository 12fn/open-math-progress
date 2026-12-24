"""First certificate for Theorem Q (a) (proof.md, section 16), exact fractions, throughputs by convolution.  Each line of
table_local_optima_N5_40.txt holds N, four workloads, an allocation A and an allocation B, ten servers each.  Checked for every line:
each move of one server away from A lowers the throughput; B is strictly better than A; greedy, run from the definition, ends at A.
Greedy meets ties only between the two centres of workload 1 when these have equally many servers; both choices lead to the same end."""
import sys
from pathlib import Path
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from fractions import Fraction as F
def seq(r,c,N):
    a=[F(1)]
    for n in range(1,N+1): a.append(a[-1]*r/min(n,c))
    return a
def TH(rs,cs,N,memo={}):
    g=[F(1)]+[F(0)]*N
    for r,c in zip(rs,cs):
        k=(r,c,N)
        if k not in memo: memo[k]=seq(r,c,N)
        a=memo[k]; g=[sum(g[i]*a[n-i] for i in range(n+1)) for n in range(N+1)]
    return g[N-1]/g[N]
def moves(rs,c,N):                          # relative change of the throughput by the best single move, and the number of moves
    t=TH(rs,c,N); out=[]
    for i in range(len(c)):
        for j in range(len(c)):
            if i!=j and c[j]>1:
                z=list(c); z[i]+=1; z[j]-=1; out.append((TH(rs,z,N)-t)/t)
    return max(out),len(out)
def greedy(rs,C,N):                         # the end of greedy and, for each step, the number of best choices (twins count once)
    c=[1]*len(rs); path=[]
    while sum(c)<C:
        v=[TH(rs,[x+(k==i) for k,x in enumerate(c)],N) for i in range(len(c))]; b=max(v); w=[i for i in range(len(c)) if v[i]==b]
        twins=c[1]==c[2] and rs[1]==rs[2]; c[w[0]]+=1; path.append(1 if w==[1,2] and twins else len(w))
    return c,path
seen=[]
for ln in (Path(__file__).resolve().parent/"table_local_optima_N5_40.txt").read_text().splitlines():
    w=ln.split(); assert len(w)==13; N=int(w[0]); rs=[F(x) for x in w[1:5]]; A=tuple(int(x) for x in w[5:9]); B=tuple(int(x) for x in w[9:13])
    a,b=TH(rs,A,N),TH(rs,B,N); (m,k)=moves(rs,A,N); assert sum(A)==sum(B)==10 and min(A+B)>=1 and k==(12 if min(A)>1 else 9),"the allocations"
    assert a<b,("B is not better",N); assert m<0,("a single move is not worse",N)
    g,path=greedy(rs,10,N); assert tuple(g)==A,("greedy ends elsewhere",N,g); assert path==[1]*6,("a tie",N)
    seen.append(N); print("N",N,"workloads",*rs,"greedy ends at",A,"best single move %.2e"%float(m),"but",B,"is better by %.2e"%float(b/a-1),flush=True)
    if N==5:
        assert rs==[F(37,100),1,1,F(228,125)] and A==(2,2,2,4) and B==(1,3,3,3) and "%.2e %.2e"%(m,b/a-1)=="-2.06e-04 4.16e-05","the example with five jobs"
        five=[(c,TH(rs,c,5)) for c in ((2,2,2,4),(1,3,3,3),(1,2,3,4),(1,3,2,4),(1,2,2,5),(3,1,2,4),(3,2,1,4),(2,1,3,4),(2,3,1,4),(2,1,2,5),(2,2,1,5),(3,2,2,3),(2,3,2,3),(2,2,3,3))]
        for c,t in five: print("   N = 5:",c,"%.6f"%float(t),t if c in ((2,2,2,4),(1,3,3,3)) else "")
assert seen==list(range(5,41)),seen
print(len(seen),"values of N, 5 to 40"); print("CHECK PASSED")
