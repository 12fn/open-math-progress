"""Independent brute force: every set partition of the bk plots into v=b(k-1)+1 labels,
rank test from the actual model matrix, E = 1/min nonzero eigenvalue of the GLS
treatment information matrix. Uses no tree lemma and nothing from the author's code."""
import numpy as np, sys, time
from collections import Counter
def partitions(n,m):
    a=[0]*n
    def rec(i,mx):
        if m-mx>n-i: return
        if i==n:
            if mx==m: yield tuple(a)
            return
        for c in range(min(mx+1,m)):
            a[i]=c
            yield from rec(i+1,max(mx,c+1))
    yield from rec(0,0)
def ar1(k,r): return np.array([[1.0 if i==j else r**abs(i-j) for j in range(k)] for i in range(k)])
def run(b,k,Rs):
    n=b*k; v=b*(k-1)+1; L=np.kron(np.eye(b),np.ones((k,1)))
    Ws=[]
    for name,R in Rs:
        Vi=np.kron(np.eye(b),np.linalg.inv(R))
        Ws.append(Vi-Vi@L@np.linalg.solve(L.T@Vi@L,L.T@Vi))
    P=np.eye(n)-L@L.T/k
    cs=(k-1)//2; centres={cs,k//2}
    best=[[] for _ in Rs]; tot=conn=0; nb=0
    keep=[];vals=[[] for _ in Rs]
    def flush(buf):
        nonlocal conn,nb
        A=np.array(buf); X=(A[:,:,None]==np.arange(v)[None,None,:]).astype(float)
        XT=X.transpose(0,2,1)
        w=np.linalg.eigvalsh(XT@P@X)         # connectedness under rank C_d = v-1
        ok=w[:,1]>1e-9; X=X[ok];XT=XT[ok];A=A[ok]; conn+=len(A)
        if not len(A): return
        keep.append(A)
        for t,W in enumerate(Ws): vals[t].append(1/np.linalg.eigvalsh(XT@W@X)[:,1])
    buf=[]
    for a in partitions(n,v):
        tot+=1; buf.append(a)
        if len(buf)==4000: flush(buf);buf=[]
    if buf: flush(buf)
    A=np.concatenate(keep)
    def kind(a):
        c=Counter(a); m=[x for x in c if c[x]>1]
        pos=[[i for i in range(n) if a[i]==x] for x in m]
        star=len(m)==1 and len(pos[0])==b and [p//k for p in pos[0]]==list(range(b))
        cen=star and all(p%k in centres for p in pos[0])
        return star,cen
    kinds=np.array([kind(a) for a in A.tolist()])
    print(f"b={b} k={k} partitions={tot} connected={conn} stars={kinds[:,0].sum()} central={kinds[:,1].sum()}")
    for t,(name,R) in enumerate(Rs):
        e=np.concatenate(vals[t]); mn=e.min(); opt=e<mn*(1+1e-9)
        ex=np.array_equal(opt,kinds[:,1]); exs=np.array_equal(opt,kinds[:,0])
        rest=e[~kinds[:,1]].min() if (~kinds[:,1]).any() else np.nan
        print(f"   {name}: E*={mn:.10f} #opt={opt.sum()} opt==central:{ex} opt==stars:{exs} best_other-E*={rest-mn:.3e} nonstar-E*={(e[~kinds[:,0]].min()-mn) if (~kinds[:,0]).any() else float('nan'):.3e}")
    sys.stdout.flush()
if __name__=='__main__':
    rs=[0,.02,.1,.3,.5,.7,.9,.98]
    for b,k in [(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,3),(3,4),(3,5),(3,6),(3,7),(4,3),(4,4)]+([(4,5)] if len(sys.argv)>1 else []):
        t0=time.time(); run(b,k,[(f"r={r}",ar1(k,r)) for r in (rs if b*k<20 or k==7 or b==2 else [0,.1,.5,.9])]); print("   %.0fs"%(time.time()-t0),flush=True)
