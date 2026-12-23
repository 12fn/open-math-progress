"""Independent rank test (does not use the rescaling).  Ranks of the differential of (tr A^k, (A^k)_{o,i}), which is a polynomial change of
coordinates away from the input-output coefficients, at a random point of the parameter space of each model (G,In,Out,L).
Checks, for every leak set L: Theorem A (L contains T => same rank as all leaks) and Theorem B (sufficiency always; equivalence when maximal).
Usage: check_ranks.py n {all|random COUNT} SEED {mod|exact}"""
import sys, random, itertools, collections, time
import numpy as np
from flint import nmod_mat, fmpz_mat, fmpz, nmod
n=int(sys.argv[1]); mode=sys.argv[2]; a=3; 
if mode=='random': COUNT=int(sys.argv[3]); a=4
rnd=random.Random(int(sys.argv[a])); exact=sys.argv[a+1]=='exact'; p=536870909  # prime below 2^29
P=[(j,i) for j in range(n) for i in range(n) if i!=j]
def reach(E,tgt):
    S=set(tgt); ch=True
    while ch:
        ch=False
        for j,i in E:
            if i in S and j not in S: S.add(j); ch=True
    return S
mul=(lambda X,Y: X.dot(Y)) if exact else (lambda X,Y: X.dot(Y)%p)
def rank(E,In,Out,L):
    hi=10**4 if exact else p-1
    A=np.zeros((n,n),dtype=object if exact else np.int64)
    for j,i in E: A[i,j]=rnd.randint(1,hi)
    for v in range(n): A[v,v]=-sum(int(A[i,v]) for i in range(n) if i!=v)-(rnd.randint(1,hi) if v in L else 0)
    if not exact: A%=p
    cols=[]
    for o in Out:
        H=sorted(reach(E,[o])); m=len(H); idx={v:k for k,v in enumerate(H)}; AH=A[np.ix_(H,H)]
        pw=[np.eye(m,dtype=A.dtype)]
        for _ in range(m): pw.append(mul(pw[-1],AH))
        def put(D):
            F=np.zeros((n,n),dtype=A.dtype); F[np.ix_(H,H)]=D; cols.append(F)
        for k in range(1,m+1): put(k*pw[k-1].T if exact else k*pw[k-1].T%p)
        for i in In:
            if i not in H: continue
            for k in range(1,m):
                D=np.zeros((m,m),dtype=A.dtype)
                for q in range(k):
                    D=D+np.outer(pw[q][idx[o],:],pw[k-1-q][:,idx[i]])%p if not exact else D+np.outer(pw[q][idx[o],:],pw[k-1-q][:,idx[i]])
                put(D if exact else D%p)
    rows=[[int(F[i,j]-(0 if j in L else F[j,j])) for F in cols] for j,i in E]+[[int(F[v,v]) for F in cols] for v in L]
    if not rows: return 0
    return fmpz_mat(rows).rank() if exact else nmod_mat(len(rows),len(cols),[x%p for r in rows for x in r],p).rank()
def crit(E,T,L):   # |N[X]| >= |X|+1 for every nonempty X in V\L, all of T counted as one vertex '*'
    W=[v for v in range(n) if v not in L]; nb={v:{('*' if v in T else v)}|{('*' if i in T else i) for j,i in E if j==v} for v in W}
    return all(len(set().union(*(nb[v] for v in X)))>=len(X)+1 for r in range(1,len(W)+1) for X in itertools.combinations(W,r))
def rk(*z): return max(rank(*z) for _ in range(1))
subs=[tuple(c) for r in range(n+1) for c in itertools.combinations(range(n),r)]
def canon(E,In):   # orbit representative under permutations fixing compartment 0
    k=(tuple(sorted(E)),tuple(sorted(In)))
    return all(k<=(tuple(sorted((q[j],q[i]) for j,i in E)),tuple(sorted(q[i] for i in In))) for q in ([0]+list(s) for s in itertools.permutations(range(1,n))))
def models():
    if mode=='all':
        for m in range(2**len(P)):
            E=[P[k] for k in range(len(P)) if m>>k&1]
            for In in subs[1:]:
                if canon(E,In): yield E,In,(0,)
    else:
        for _ in range(COUNT):
            E=rnd.sample(P,rnd.randint(n-1,min(len(P),2*n+2))); yield E,tuple(rnd.sample(range(n),rnd.randint(1,2))),tuple(rnd.sample(range(n),1 if rnd.random()<.6 else 2))
C=collections.Counter(); t0=time.time(); ex={}
for E,In,Out in models():
    T=set(In)|set(Out); full=range(n); r0=rk(E,In,Out,full); oc=len(reach(E,Out))==n
    good=(len(Out)==1 and oc) ; mxl=r0==len(E)+len(T); C['models']+=1; C['output connectable, one output']+=good; C['  of these non-maximal']+=good and not mxl
    Ls=subs if n<=4 else [tuple(sorted(T|set(rnd.sample(range(n),rnd.randint(0,2))))),tuple(sorted(T))]+[tuple(rnd.sample(range(n),rnd.randint(0,n-1))) for _ in range(4)]
    for L in Ls:
        r=rk(E,In,Out,L); k=crit(E,T,L); 
        if (T<=set(L) or k) and r!=r0:       # an unlucky random point can only lower a rank: retry before calling it a violation
            for _ in range(3): r0=max(r0,rank(E,In,Out,full)); r=max(r,rank(E,In,Out,L))
        if T<=set(L):
            C['A tested']+=1
            if r!=r0: C['A VIOLATION']+=1; ex.setdefault('A',(E,In,Out,L,r0,r))
            if oc and not k: C['crit fails for L>=T VIOLATION']+=1
        if k:
            C['B sufficiency tested']+=1
            if r!=r0: C['B VIOLATION']+=1; ex.setdefault('B',(E,In,Out,L,r0,r))
        if good and mxl:
            C['B equivalence tested']+=1; C['  criterion false']+=not k
            if (r==r0)!=k: C['Biff VIOLATION']+=1; ex.setdefault('Biff',(E,In,Out,L,r0,r))
        if good and not mxl and not k:
            C['non-maximal, criterion fails']+=1; C['  yet dimension kept']+=r==r0
            if r==r0: ex.setdefault('kept',(E,In,Out,L,r0,r))
print("n",n,sys.argv[2:],round(time.time()-t0,1),"s")
for k in C: print("  ",k,C[k])
print("  examples",ex,flush=True)
bad=sum(C[k] for k in C if 'VIOLATION' in k); print('   violations',bad)
if bad: sys.exit(1)
