# crossing double stars D(a,b): n=3 good (unsat), n=4 bad (sat + naive recheck)
import itertools,sys,time
from z3 import *
def run(a,b,n,to):
    k=a+b+2;N=(k-1)*(n-1)+1;s=Solver();s.set("timeout",to*1000)
    v={(i,j):Bool(f"e{i}_{j}") for i in range(N) for j in range(i+1,N)}
    for c in itertools.combinations(range(N),n): s.add(Or([v[p] for p in itertools.combinations(c,2)]))
    # l is "R-rich after r": count red (l,j), j>r ; define both as PbLe under guard
    for l in range(N):
        for r in range(l+1,N):
            if l<a or N-1-r<b: continue
            s.add(Or(Not(v[l,r]),PbLe([(v[i,r],1) for i in range(l)],a-1),PbLe([(v[l,j],1) for j in range(r+1,N)],b-1)))
    t=time.time();r=s.check();
    if r==sat:
        m=s.model();h={p:is_true(m.eval(v[p],model_completion=True)) for p in v}
        ok=all(any(h[p] for p in itertools.combinations(c,2)) for c in itertools.combinations(range(N),n))
        for l in range(N):
            for q in range(l+1,N):
                if h[l,q] and sum(h[i,q] for i in range(l))>=a and sum(h[l,j] for j in range(q+1,N))>=b: ok=False
        r=f"sat recheck={ok}"
        open("ds4_new.txt","a").write(f"{a} {b} {n} {N} "+"".join("01"[not h[p]] for p in sorted(h))+"\n")
    print(f"D({a},{b}) n={n} N={N}: {r} {time.time()-t:.1f}s",flush=True)
n=int(sys.argv[1])
for k in range(int(sys.argv[4]) if len(sys.argv)>4 else 4,int(sys.argv[2])+1):
    for a in range(1,(k-2)//2+1): run(a,k-2-a,n,int(sys.argv[3]))
