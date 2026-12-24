"""Program 2 (separate from program 1, shares no code): throughput from the definition, as
(sum over all states of weight * busy servers at centre 1)/(workload 1 * sum of weights), all states listed.
Checks table_N3_59.txt again, and the family N=60..90 (stride 6), workloads (4,9,8(N-5)), C=N+3."""
import sys,pathlib
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def weights(load,servers,jobs):
    w=[0]*(jobs+1); w[jobs]=load**jobs
    n=jobs
    while n>0:                       # balance: w(n-1)*load = w(n)*min(n,servers)
        q,rem=divmod(w[n]*min(n,servers),load); assert rem==0; w[n-1]=q; n-=1
    return w
class Net:
    def __init__(s,loads,jobs): s.l=loads; s.n=jobs; s.memo={}; s.val={}
    def w(s,i,c):
        if (i,c) not in s.memo: s.memo[i,c]=weights(s.l[i],c,s.n)
        return s.memo[i,c]
    def through(s,a):                # returns (numerator, denominator)
        if a not in s.val:
            x,y,z=(s.w(i,a[i]) for i in range(3)); num=den=0
            for n1 in range(s.n+1):
                inner=sum(y[n2]*z[s.n-n1-n2] for n2 in range(s.n-n1+1))
                den+=x[n1]*inner; num+=x[n1]*inner*min(n1,a[0])
            s.val[a]=(num,den*s.l[0])
        return s.val[a]
    def less(s,a,b):
        p,q=s.through(a),s.through(b); return p[0]*q[1]<q[0]*p[1]
def follow(loads,jobs,total,strict=True):
    net=Net(loads,jobs); a=(1,1,1)
    for _ in range(total-3):
        opts=[tuple(v+(k==i) for k,v in enumerate(a)) for i in range(3)]; best=opts[0]
        for o in opts[1:]:
            if net.less(best,o): best=o
        if strict: assert all(o==best or net.less(o,best) for o in opts)
        a=best
    return a,net
here=pathlib.Path(__file__).resolve().parent; count=0
for line in (here/'table_N3_59.txt').read_text().splitlines():
    if line.startswith('#'): continue
    v=[int(t) for t in line.split()]; a,net=follow(tuple(v[1:4]),v[0],v[4])
    assert a==tuple(v[5:8]); assert net.less(a,tuple(v[8:11])); assert sum(v[8:11])==v[4]; count+=1
assert count==57; print("57 rows confirmed from the state sums")
FAMILY=range(60,91,6); done=0
for N in FAMILY:
    a,net=follow((4,9,8*(N-5)),N,N+3); assert a==(1,3,N-1); assert net.less(a,(2,2,N-1)); done+=1; print("family N",N,"greedy",a,"worse than",(2,2,N-1))
assert done==len(FAMILY)==6
print("CHECK PASSED")
