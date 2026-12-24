"""Second certificate for Theorem Q (a) (proof.md, section 16), written separately from local_optimum_certificate_1.py: the same claims for
N = 5 to 40 from the state probabilities themselves.  All states (n1..n4) with sum N are summed, with weights
prod r_i^n_i/prod_{k<=n_i} min(k,c_i) as integers over one common denominator; throughput = E min(n_1,c_1)/r_1, required to agree
exactly with E min(n_4,c_4)/r_4."""
import sys
from pathlib import Path
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from fractions import Fraction as F
from math import lcm
def thr(r,c,N):
    D=lcm(*(x.denominator for x in r)); R=[int(x*D) for x in r]; w=[]
    for x,k in zip(R,c):                                # integer weights: r_i^n -> R_i^n (common factor D^-N), 1/beta(n) -> beta(N)/beta(n)
        beta=[1]
        for n in range(1,N+1): beta.append(beta[-1]*min(n,k))
        w.append([x**n*(beta[N]//beta[n]) for n in range(N+1)])
    tot=b1=b4=0
    for n1 in range(N+1):
        s1=0
        for n4 in range(N-n1+1):
            q=N-n1-n4; m=sum(w[1][k]*w[2][q-k] for k in range(q+1))*w[3][n4]; s1+=m; b4+=m*w[0][n1]*min(n4,c[3])
        tot+=s1*w[0][n1]; b1+=s1*w[0][n1]*min(n1,c[0])
    t=F(b1,tot)/r[0]; assert t==F(b4,tot)/r[3],"two centres give different throughputs"; return t
seen=[]; compared=0
for ln in (Path(__file__).resolve().parent/"table_local_optima_N5_40.txt").read_text().splitlines():
    w=ln.split(); N=int(w[0]); r=tuple(map(F,w[1:5])); A=tuple(map(int,w[5:9])); B=tuple(map(int,w[9:13]))
    ta=thr(r,A,N); assert sum(A)==sum(B)==10; assert thr(r,B,N)>ta,("B is not better",N)
    for i in range(4):
        for j in range(4):
            if i!=j and A[j]>=2: z=[A[k]+(k==i)-(k==j) for k in range(4)]; assert thr(r,z,N)<ta,("a single move is not worse",N); compared+=1
    c=(1,1,1,1)                                         # greedy from the start, all choices; twins by symmetry
    while sum(c)<10:
        v={tuple(c[k]+(k==i) for k in range(4)):None for i in range(4)}
        for z in v: v[z]=thr(r,z,N)
        top=max(v.values()); w2=[z for z in v if v[z]==top]; assert len(w2)==1 or (len(w2)==2 and w2[0]==(w2[1][0],w2[1][2],w2[1][1],w2[1][3]) and r[1]==r[2]),("a tie",N); c=w2[0]
    assert c==A,("greedy ends elsewhere",N,c); seen.append(N)
assert seen==list(range(5,41)) and compared==35*12+9,(seen,compared)
print("36 values of N, 5 to 40:",compared,"single moves, all strictly worse; greedy ends there; the other allocation is strictly better"); print("CHECK PASSED")
