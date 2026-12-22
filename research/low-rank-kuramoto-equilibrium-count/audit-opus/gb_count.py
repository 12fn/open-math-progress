"""Independent count of torus equilibria over F_p by a Groebner basis (msolve/F4).

Affine system in x_1..x_{n-1}, y_1..y_{n-1} with x_n=y_n=1:
    x_i y_i = 1,   x_i (K y)_i - y_i (K x)_i = b_i   (i<n),
K = V J V^t random of rank r over F_p, random diagonal is irrelevant.
The dimension of the quotient ring is the number of solutions with multiplicity.
Usage: gb_count.py n r seed [offdiag]
"""
import sys, random, subprocess, os, re, tempfile
from math import comb
MS=os.environ["MSOLVE"]; P=1073741827
def C(n,r): return sum(comb(n,p)*sum(comb(p-1,j)*comb(n-p-1,j) for j in range(r)) for p in range(1,n))
def system(n,r,seed):
    R=random.Random(seed*1000003+97*n+r)
    V=[[R.randrange(1,P) for _ in range(r)] for _ in range(n)]
    J=[R.randrange(1,P) for _ in range(r)]
    K=[[sum(J[k]*V[i][k]*V[j][k] for k in range(r))%P for j in range(n)] for i in range(n)]
    b=[R.randrange(1,P) for _ in range(n-1)]
    vs=[f"x{i}" for i in range(n-1)]+[f"y{i}" for i in range(n-1)]
    X=[f"x{i}" for i in range(n-1)]+[None]; Y=[f"y{i}" for i in range(n-1)]+[None]
    eqs=[f"x{i}*y{i}-1" for i in range(n-1)]
    def m(c,*f): return f"{c%P}"+"".join("*"+g for g in f if g)
    for i in range(n-1):
        t=[]
        for j in range(n):
            if j!=i:
                t.append(m(K[i][j],X[i],Y[j])); t.append(m(-K[i][j],Y[i],X[j]))
        t.append(m(-b[i])); eqs.append("+".join(t))
    return vs,eqs
def std_count(vs,lead):
    """number of monomials outside the monomial ideal <lead> (must be finite)"""
    nv=len(vs); L=[tuple(l) for l in lead]
    assert all(any(all(e==0 for k,e in enumerate(l) if k!=v) and l[v]>0 for l in L) for v in range(nv)) or L==[(0,)*nv],"not zero-dimensional"
    cur={(0,)*nv}; tot=0
    supp=[[(k,e) for k,e in enumerate(l) if e] for l in L]
    byvar=[[s for s in supp if any(k==v for k,_ in s)] for v in range(nv)]
    if L==[(0,)*nv]: return 0,[]
    H=[]
    while cur:
        H.append(len(cur)); nxt=set()
        for u in cur:
            for v in range(nv):
                w=u[:v]+(u[v]+1,)+u[v+1:]
                if w in nxt: continue
                if any(all(w[k]>=e for k,e in s) for s in byvar[v]): continue
                nxt.add(w)
        cur=nxt
    return sum(H),H
if __name__=="__main__":
    n,r,seed=map(int,sys.argv[1:4])
    vs,eqs=system(n,r,seed)
    d=tempfile.mkdtemp(); f=d+"/in.ms"; o=d+"/out.ms"
    open(f,"w").write(",".join(vs)+f"\n{P}\n"+",\n".join(eqs)+"\n")
    subprocess.run([MS,"-g","1","-t",os.environ.get("THREADS","4"),"-f",f,"-o",o],check=True)
    t=open(o).read(); t="".join(l for l in t.splitlines() if not l.startswith("#"))
    t=t[t.index("[")+1:t.rindex("]")]
    lead=[]
    for mon in t.split(","):
        e=[0]*len(vs); 
        for g in re.findall(r"([xy]\d+)(?:\^(\d+))?",mon): e[vs.index(g[0])]+=int(g[1] or 1)
        lead.append(e)
    c,H=std_count(vs,lead)
    print(f"n={n} r={r} seed={seed} dim={c} formula={C(n,r)} {'OK' if c==C(n,r) else 'DIFF'} hilbert={H}",flush=True)
