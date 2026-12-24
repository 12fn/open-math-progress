"""Three additions to Theorems L and Q (proof.md, sections 14 and 16), in exact fractions.
1. More than four centres: 1, 3 and 6 further centres with workload 10^-9 and one server each are added to networks of
   table_local_optima_N5_40.txt.  Greedy ends at the old allocation with one server at every new centre; every single move is worse; the
   other allocation is better.  A test for these numbers; the proof (a limit) is on paper.
2. N = 5: throughput fails the exchange property of M-concave functions on the allocations of ten servers.
3. 0.7 (1 - 1/sqrt(N)) is above 1/2 exactly from N = 13 on."""
import sys
from pathlib import Path
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from fractions import Fraction as F
def seq(r,c,N,memo={}):
    if (r,c,N) not in memo:
        a=[F(1)]
        for n in range(1,N+1): a.append(a[-1]*r/min(n,c))
        memo[r,c,N]=a
    return memo[r,c,N]
def conv(items,N,memo={}):                       # items: tuple of (workload, servers); prefixes are kept
    if not items: return [F(1)]+[F(0)]*N
    if (items,N) not in memo:
        g=conv(items[:-1],N); a=seq(*items[-1],N); memo[items,N]=[sum(g[i]*a[n-i] for i in range(n+1)) for n in range(N+1)]
    return memo[items,N]
def TH(rs,cs,N): g=conv(tuple(sorted(zip(rs,cs),key=lambda x:(-x[1],x[0]))),N); return g[N-1]/g[N]
def move(c,i,j): z=list(c); z[i]+=1; z[j]-=1; return tuple(z)
rows=[]
for ln in (Path(__file__).resolve().parent/"table_local_optima_N5_40.txt").read_text().splitlines():
    w=ln.split(); rows.append((int(w[0]),[F(x) for x in w[1:5]],tuple(map(int,w[5:9])),tuple(map(int,w[9:13]))))
done=0; moves=0
for N,r,A,B in rows:
    if N not in (5,6,7,8,9,10,12,15,20,26): continue
    for extra in (1,3,6):
        rs=r+[F(1,10**9)]*extra; a=A+(1,)*extra; b=B+(1,)*extra; M=4+extra; t=TH(rs,a,N); assert TH(rs,b,N)>t,"the other allocation is better"
        for i in range(M):
            for j in range(M):
                if i!=j and a[j]>1: assert TH(rs,move(a,i,j),N)<t,"a single move is not worse"; moves+=1
        c=(1,)*M
        while sum(c)<10+extra:
            o=[tuple(x+(k==i) for k,x in enumerate(c)) for i in range(M)]; v=[TH(rs,z,N) for z in o]; w=[i for i in range(M) if v[i]==max(v)]
            assert len(w)==1 or (w==[1,2] and c[1]==c[2]),"a tie"; c=o[w[0]]
        assert c==a,"greedy ends elsewhere"; done+=1
assert (done,moves)==(30,sum((12 if n!=6 else 9)+(4 if n!=6 else 3)*e for n in (5,6,7,8,9,10,12,15,20,26) for e in (1,3,6))),(done,moves)
print(done,"networks with 5, 7 and 10 centres:",moves,"single moves, all strictly worse; greedy ends at the local optimum, which is not best")
N,r,A,B=rows[0]; assert (N,A,B)==(5,(2,2,2,4),(1,3,3,3)); f=lambda c:TH(r,c,N)
gap=[]
for j in (0,3):                                  # centre 2 of B gives a server to a centre j where A has more; the reverse in A
    x,y=move(B,j,1),move(A,1,j); assert f(A)+f(B)>f(x)+f(y),"exchange property"; gap.append(float(f(A)+f(B)-f(x)-f(y))); print("f(A)+f(B) >","f"+str(x),"+","f"+str(y),"by %.1e"%gap[-1])
assert all("%.1e"%g=="5.0e-04" for g in gap)
G=lambda N: 49<4*N                               # 0.7(1-1/sqrt(N)) > 1/2  iff  1/sqrt(N) < 2/7  iff  4N > 49
assert [N for N in range(1,1000) if G(N)][0]==13 and "%.4f %.4f"%(.7*(1-13**-.5),.7*(1-12**-.5))=="0.5059 0.4979"
print("0.7(1-1/sqrt(N)) is 0.4979 at N = 12 and 0.5059 at N = 13"); print("CHECK PASSED")
