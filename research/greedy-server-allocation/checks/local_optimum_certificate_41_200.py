"""Theorem Q (a) for N = 41 to 200 (proof.md, section 16), from table_local_optima_N41_200.txt, in the form of the table for N = 5 to 40.
Integers only.  With r_i = R_i/D the numbers D^n G(n) prod_i beta_i(N) are integers, beta_i(n) = prod_{k<=n} min(k,c_i); they are the convolution of a pair
sequence for centres 1, 2 and one for centres 3, 4, and TH = D G(N-1)/G(N), so throughputs are compared by multiplying out.
For every N: the 12 single moves, all choices of greedy at every step, and the better allocation.  The same code is first run on N = 5 to 40.
A number of jobs as only argument (for example 200) restricts the run to that line of the table."""
import sys,time
from pathlib import Path
if not __debug__: sys.exit("do not run with -O")
only=None
if len(sys.argv)==2 and sys.argv[1].isdigit() and 41<=int(sys.argv[1])<=200: only=int(sys.argv[1])
elif len(sys.argv)>1: sys.exit("unknown argument: give no argument, or one N from 41 to 200")
from fractions import Fraction as F
from math import lcm
HERE=Path(__file__).resolve().parent
def certify(line):
    w=line.split(); assert len(w)==13; N=int(w[0]); r=[F(x) for x in w[1:5]]; A=tuple(map(int,w[5:9])); B=tuple(map(int,w[9:13])); assert sum(A)==sum(B)==10 and min(A+B)>=1
    D=lcm(*(x.denominator for x in r)); R=[int(x*D) for x in r]; single={}; pairs={}; value={}
    def seq(i,c):
        if (i,c) not in single:
            beta=[1]
            for n in range(1,N+1): beta.append(beta[-1]*min(n,c))
            single[i,c]=[R[i]**n*(beta[N]//beta[n]) for n in range(N+1)]
        return single[i,c]
    def pair(i,c,d):
        if (i,c,d) not in pairs:
            a=seq(i,c); b=seq(i+1,d)[::-1]; pairs[i,c,d]=[sum(map(int.__mul__,a[:n+1],b[N-n:])) for n in range(N+1)]
        return pairs[i,c,d]
    def TH(c):                                   # (numerator, denominator)
        if c not in value:
            p,q=pair(0,c[0],c[1]),pair(2,c[2],c[3]); value[c]=tuple(sum(map(int.__mul__,p[:n+1],q[n::-1])) for n in (N-1,N))
        return value[c]
    def less(c,d): (a,b),(e,f)=TH(c),TH(d); return a*f<e*b
    assert less(A,B),("B is not better",N)
    moves=[tuple(A[k]+(k==i)-(k==j) for k in range(4)) for i in range(4) for j in range(4) if i!=j and A[j]>1]
    assert all(less(z,A) for z in moves),("a single move is not worse",N)
    c=(1,1,1,1)
    while sum(c)<10:
        o=[tuple(c[k]+(k==i) for k in range(4)) for i in range(4)]; top=[z for z in o if not any(less(z,y) for y in o)]
        assert len(top)==1 or (r[1]==r[2] and c[1]==c[2] and top==[o[1],o[2]]),("a tie",N); c=top[0]
    assert c==A,("greedy ends elsewhere",N,c)
    (a,b),(e,f)=TH(A),TH(B); return N,A,B,r,len(moves),F(e*b-a*f,a*f)
start=time.time()
if only is None:
    small=[certify(x) for x in (HERE/"table_local_optima_N5_40.txt").read_text().splitlines()]; assert [x[0] for x in small]==list(range(5,41)) and "%.2e"%small[0][5]=="4.16e-05"
    print("N = 5 to 40: agrees with the other two programs")
rows=[x for x in (HERE/"table_local_optima_N41_200.txt").read_text().splitlines() if only is None or int(x.split()[0])==only]; done=[]
for x in rows:
    N,A,B,r,k,gain=certify(x); assert A==(2,2,2,4) and B==(1,3,3,3) and r[1]==r[2]==1 and k==12,"the shape of the example"
    done.append(N)
    if N in (41,50,75,100,125,150,175,200): print("N",N,"workloads",*r,"greedy ends at",A,"every single move is worse,",B,"is better by %.1e"%gain,flush=True)
assert done==(list(range(41,201)) if only is None else [only]),"the numbers of jobs"
print(len(done),"value(s) of N"); print("CHECK PASSED")
