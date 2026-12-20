#!/usr/bin/env python3
# Independent sanity tests. usage: strip_test.py k H mode [args]
#  mode exact m      : longest path length n with exactly m points per column (labels 0..H-1)
#  mode dens P Q [nonempty] : is there a cycle (periodic config) with mean points/column > P/Q ? also >= P/Q
import sys, numpy as np
sys.setrecursionlimit(10000)
k=int(sys.argv[1]); H=int(sys.argv[2]); mode=sys.argv[3]
def gen_cols(start,cur,out):
    out.append(tuple(cur))
    for y in range(start,H):
        cur.append(y); gen_cols(y+k+1,cur,out); cur.pop()
cols=[]; gen_cols(0,[],cols)
if mode=='exact':
    m=int(sys.argv[4]); cols=[c for c in cols if len(c)==m]
elif 'nonempty' in sys.argv: cols=[c for c in cols if c]
nc=len(cols)
def ok(a,b,d): return all(abs(x-y)+d>=k+1 for x in a for y in b)
comp=[[ {j for j in range(nc) if ok(cols[i],cols[j],d)} for i in range(nc)] for d in range(k+1)]
states={}; 
def ext(win):
    if len(win)==k:
        states[tuple(win)]=len(states); return
    cand=comp[1][win[-1]] if win else range(nc)
    for c in cand:
        if all(c in comp[d][win[-d]] for d in range(2,len(win)+1)):
            win.append(c); ext(win); win.pop()
ext([])
src=[];dst=[];wt=[]
for s,i in states.items():
    for c in comp[1][s[-1]]:
        if all(c in comp[d][s[k-d]] for d in range(2,k+1)):
            src.append(i); dst.append(states[s[1:]+(c,)]); wt.append(len(cols[c]))
src=np.array(src,dtype=np.int64);dst=np.array(dst,dtype=np.int64);wt=np.array(wt,dtype=np.int64)
V=len(states); print(f"k={k} H={H} cols={nc} states={V} edges={len(src)}",flush=True)
if mode=='exact':
    alive=np.ones(V,bool); t=0
    while alive.any() and t<=V:
        na=np.zeros(V,bool); na[dst[alive[src]]]=True; alive=na; t+=1
    if alive.any(): print("  infinite walks exist (feasible for all n)")
    else: print("  longest feasible path: n =",k+t-1, " => infeasible for n >=",k+t)
else:
    P=int(sys.argv[4]);Q=int(sys.argv[5])
    order=np.argsort(dst,kind='stable'); s2=src[order]; d2=dst[order]; w2=Q*wt[order]-P
    starts=np.flatnonzero(np.r_[True,d2[1:]!=d2[:-1]]); tgt=d2[starts]
    import os
    for eps,name in (((0,"mean > P/Q"),) if os.environ.get("NOEQ") else ((0,"mean > P/Q"),(1,"mean >= P/Q (scaled eps)"))):
        # eps: multiply weights by big and add 1 => detects cycles of mean >= P/Q
        big=V+1
        ww=w2*big+eps if eps else w2
        d=np.zeros(V,dtype=np.int64); it=0; conv=False
        lim=int(abs(ww).max())*(V+1)
        while True:
            it+=1
            best=np.maximum.reduceat(d[s2]+ww,starts)
            nd=d.copy(); nd[tgt]=np.maximum(nd[tgt],best)
            if (nd==d).all(): conv=True;break
            d=nd
            if d.max()>lim or it>200000: break
        print(f"  cycle with {name} for P/Q={P}/{Q}: {'NO (potential converged, %d its)'%it if conv else 'YES/not converged (%d its)'%it}",flush=True)
