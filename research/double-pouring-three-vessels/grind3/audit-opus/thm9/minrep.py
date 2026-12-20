# Brute-force check of Section 10.3 reduction: minimal-rank-sum representations
# satisfy (a) least ranks, (b) a positive increment after a run of c digits is >= c+1.
import itertools, random, math, sys
def digits(k,m,r):
    w=2**(k-r); L=w*(m//w); return (L,L+w)
def check(k,m,b):
    best={}
    def rec(i,prev,W,rs,xs):
        if i==b:
            key=W; sr=sum(rs)
            if key not in best or sr<best[key][0]: best[key]=(sr,[(tuple(rs),tuple(xs))])
            elif sr==best[key][0]: best[key][1].append((tuple(rs),tuple(xs)))
            return
        for r in range(prev,k+1):
            for X in set(digits(k,m,r)):
                rec(i+1,r,W+(2**i)*X,rs+[r],xs+[X])
    rec(0,0,0,[],[])
    viol=0
    for W,(sr,reps) in best.items():
        for rs,xs in reps:
            prev=0; run=0; lastr=None
            for i,(r,X) in enumerate(zip(rs,xs)):
                # least rank >= prev with X an endpoint
                least=min(rr for rr in range(prev,k+1) if X in digits(k,m,rr))
                if least!=r: viol+=1; print("notleast",k,m,rs,xs); break
                if lastr is not None and r>lastr and r-lastr<run+1:
                    viol+=1; print("inc",k,m,rs,xs); break
                run = run+1 if r==lastr else 1
                lastr=r; prev=r
    return len(best),viol
tot=0
for k in range(1,7):
    for m in range(0,2**k):
        for b in range(1,6):
            n,v=check(k,m,b); tot+=v
print("violations",tot)
