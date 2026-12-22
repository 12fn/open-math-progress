"""Referee's independent checker (written before reading check.py/build.py)."""
import sys, os, glob, numpy as np
from collections import Counter
def audit(path, kind, q):
    rows=[l.split() for l in open(path) if l.strip()]
    err=[]
    W=np.array([[int(t) for t in r] for r in rows])
    n,L=W.shape
    exp=(2*q+1,2*q-3) if kind=='P' else (5*q,5*q-1)
    if (n,L)!=exp: err.append(f"dims {n,L} != {exp}")
    if W.min()<0 or W.max()>=q: err.append("alphabet")
    # column populations (cell sizes); one row per point per column is automatic from encoding
    pops=np.stack([np.bincount(W[:,c],minlength=q) for c in range(L)])
    want=sorted([3]+[2]*(q-1)) if kind=='P' else [5]*q
    if any(sorted(p)!=want for p in pops): err.append("cell sizes")
    # symbol weights
    F=np.stack([np.bincount(W[x],minlength=q) for x in range(n)])
    lo,hi=L//q,-(-L//q)
    if F.min()<lo or F.max()>hi: err.append(f"symbol weight {F.min()}..{F.max()} not in {lo}..{hi}")
    # agreements via one-hot Gram
    H=np.zeros((n,L*q),dtype=np.int32)
    H[np.arange(n)[:,None],np.arange(L)[None,:]*q+W]=1
    G=H@H.T; assert (np.diag(G)==L).all()
    off=Counter(G[np.triu_indices(n,1)].tolist())
    if kind=='P':
        if max(off)>1: err.append("pairs")
    elif set(off)!={4}: err.append("pairs %s"%dict(off))
    d=L-max(off)
    if d!=((2*q-4) if kind=='P' else 5*q-5): err.append(f"distance {d}")
    blocks=[frozenset(np.flatnonzero(W[:,c]==r).tolist()) for c in range(L) for r in range(q)]
    distinct=len(set(blocks))
    if kind in 'PD' and distinct!=len(blocks): err.append(f"repeated blocks {distinct}/{len(blocks)}")
    # upper bound exact
    M=n+1; lam=1 if kind=='P' else 4
    a,b=divmod(M,q); mn=(q-b)*a*(a-1)//2+b*a*(a+1)//2
    if not L*mn>lam*M*(M-1)//2: err.append("bound does not exclude M+1")
    return err,dict(n=n,L=L,d=d,off=dict(off),freq=dict(Counter(F.ravel().tolist())),blocks=f"{distinct}/{len(blocks)}")
if __name__=='__main__':
    bad=0
    for f in sorted(glob.glob(os.path.join(sys.argv[1],'*.txt'))):
        s=os.path.basename(f)[:-4]; e,i=audit(f,s[0],int(s[1:])); bad+=bool(e)
        print(s,'FAIL' if e else 'ok',e or '',i)
    print('failures',bad); sys.exit(bool(bad))
