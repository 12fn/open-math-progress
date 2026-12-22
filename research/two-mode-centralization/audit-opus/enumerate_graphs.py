"""Independent floating-point enumeration (written for the audit, shares no code with check.py).

Every connected bipartite graph with part sizes (m,n), m<=n, is a multiset of n
nonempty subsets of [m] (the neighbourhoods of the big side).  With counts c_U the
Gram matrix M=sum c_U u u^T has Perron vector a (the small-side entries) and the big
side entry of type U is <u,a>/lambda.  All graphs with those sizes are covered; each
graph is scored with the root on the small side -> sizes (m,n), and on the big side
-> sizes (n,m).  Six scores: all vertices / root part, each Euclid, max, sum.
"""
import sys, itertools, numpy as np
NAMES=["all-l2","all-max","all-sum","part-l2","part-max","part-sum"]
def subsets(m):
    U=np.array([[(s>>i)&1 for i in range(m)] for s in range(1,2**m)],float)
    return U
def comps(n,k,chunk=200000):
    """weak compositions of n into k parts, in chunks"""
    buf=[]
    for bars in itertools.combinations_with_replacement(range(k),n):
        buf.append(bars)
        if len(buf)==chunk: yield np.array(buf); buf=[]
    if buf: yield np.array(buf)
def canonical(rows,U):
    # prune: small-side degrees non-increasing (any graph can be relabelled so)
    d=U[rows].sum(1)
    return (np.diff(d,axis=1)<=0).all(1)
def evaluate(rows,U):
    """rows: (B,n) indices into U. returns lam, a, b with unit full Euclid norm"""
    X=U[rows]                       # B,n,m
    M=np.einsum('bni,bnj->bij',X,X)
    m=U.shape[1]
    # connectivity by boolean closure of M
    A=(M>0).astype(float)+np.eye(m)
    R=A
    for _ in range(3): R=np.minimum(R@R,1)
    ok=(R>0).all((1,2))
    X=X[ok];M=M[ok]
    w,V=np.linalg.eigh(M)
    lam=np.sqrt(w[:,-1]);a=np.abs(V[:,:,-1])/np.sqrt(2)
    b=np.einsum('bni,bi->bn',X,a)/lam[:,None]
    return ok,lam,a,b
def scores(root,other):
    """root (B,p): root part entries; returns B,6 best over root choice"""
    N=root.shape[1]+other.shape[1];p=root.shape[1]
    S=root.sum(1)+other.sum(1);P=root.sum(1)
    mx=np.maximum(root.max(1),other.max(1));y=root.max(1)
    return np.stack([N*y-S,(N*y-S)/mx,(N*y-S)/S,p*y-P,(p*y-P)/mx,(p*y-P)/S],1)
def Hrows(m,n,big):
    """H as rows over subsets of small side (size m); big=False root on small side."""
    if not big:   # root 0 small, big side n all adjacent to 0, m-1 leaves on distinct/evenly
        s=[1]*n
        for k in range(m-1): s[k%n]|=1<<(k+1)
    else:         # root on big side, adjacent to all m; n-1 leaves spread
        s=[2**m-1]+[1<<(k%m) for k in range(n-1)]
    return np.array([[x-1 for x in s]])
def Hscore(m,n,big):
    U=subsets(m);r=Hrows(m,n,big);ok,l,a,b=evaluate(r,U);assert ok[0]
    root,other=(b,a) if big else (a,b)
    # the designated root is index 0; assert it is the best in its part
    assert root[0,0]>=root[0].max()-1e-12
    return scores(root,other)[0]
def enumerate_all(m,n):
    U=subsets(m);best=[np.full(6,-9.),np.full(6,-9.)];arg=[[None]*6,[None]*6];cnt=0
    for rows in comps(n,len(U)):
        rows=rows[canonical(rows,U)]
        if not len(rows): continue
        ok,l,a,b=evaluate(rows,U);rows=rows[ok];cnt+=len(rows)
        if not len(rows): continue
        for t,(r,o) in enumerate(((a,b),(b,a))):
            s=scores(r,o);i=s.argmax(0)
            for k in range(6):
                if s[i[k],k]>best[t][k]+1e-11: best[t][k]=s[i[k],k];arg[t][k]=rows[i[k]]+1
    return best,arg,cnt
def show(m,v):
    return ' '.join(''.join(str(i) for i in range(m) if x>>i&1) for x in v)
if __name__=="__main__":
    for spec in sys.argv[1:]:
        m,n=map(int,spec.split(','))
        best,arg,cnt=enumerate_all(m,n)
        for t in ((0,1) if m!=n else (0,)):
            h=Hscore(m,n,bool(t));d=best[t]-h
            sz=(m,n) if t==0 else (n,m)
            print(f"(n0,n1)={sz} graphs(with label redundancy)={cnt} H={h[0]:.8f} max={best[t][0]:.8f} "
                  f"H fails: "+(','.join(NAMES[k] for k in range(6) if d[k]>1e-9) or 'never'),flush=True)
            shown=set()
            for k in range(6):
                g=show(m,arg[t][k])
                if d[k]>1e-9 and g not in shown:
                    shown.add(g);print(f"     {NAMES[k]} {best[t][k]:.8f}>{h[k]:.8f} big-side nbhds: {g}",flush=True)
