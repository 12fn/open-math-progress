"""Adversarial test of Theorem 33: search all families invariant under a permutation group, every arc on a legal cycle of length <= 6, none of
full / hub, that avoid every failure found so far. Each candidate is tested exactly (exact.Fam.fail); the failure is shrunk, verified by plain
enumeration and turned into a clause that holds for every status of the other cycles. UNSAT = no counterexample with this symmetry.
usage: cegar.py n SECONDS generator [generator..]   generator = images of 0..n-1, e.g. 12345670"""
import sys,itertools,time
n=int(sys.argv[1]); LIM=float(sys.argv[2]); gens=[tuple(map(int,g)) for g in sys.argv[3:]]; sys.argv=['x','none']
from exact import Fam,canon
from pysat.solvers import Glucose4
C=[(c[0],)+p for m in range(2,n+1) for c in itertools.combinations(range(n),m) for p in itertools.permutations(c[1:])]
G={tuple(range(n))}; todo=list(G)
while todo:
    g=todo.pop()
    for h in gens:
        k=tuple(h[x] for x in g)
        if k not in G: G.add(k); todo.append(k)
act=lambda g,c:canon(tuple(g[x] for x in c)); orb={}; no=0
for c in C:
    if c not in orb:
        no+=1
        for g in G: orb[act(g,c)]=no
arcs=lambda c:[(c[k-1],c[k]) for k in range(len(c))]
S=Glucose4(); S.set_phases([-v for v in range(1,no+1)])
for a in range(n):
    for b in range(n):
        if a!=b: S.add_clause(sorted({orb[c] for c in C if len(c)<=6 and (a,b) in arcs(c)}))
S.add_clause([-v for v in range(1,no+1)])
for h in range(n):
    if all(g[h]==h for g in G): S.add_clause(sorted({-orb[c] if h in c else orb[c] for c in C}))
def cycles(L):
    A=[(v,o) for v in range(n) for o in L[v]]; su=[sorted(L[v]) for v in range(n)]; out=[]
    def go(p):
        for y in su[p[-1]]:
            if y==p[0]: out.append(tuple(p))
            elif y>p[0] and y not in p: go(p+[y])
    for v in range(n): go([v])
    return [c for c in out if len(c)>1]
def rank(L,v,o): return L[v].index(o) if o in L[v] else (len(L[v]) if o==v else 999)
def core(L,F):
    A=[c for c in cycles(L) if c in F]; out=[]
    def go(j,z):
        if j==len(A):
            for c in A:
                d=[rank(L,c[k],c[(k+1)%len(c)])-rank(L,c[k],z[c[k]]) for k in range(len(c))]
                if max(d)<=0 and min(d)<0: return
            out.append(tuple(z)); return
        go(j+1,z)
        if all(z[v]==v for v in A[j]):
            y=list(z)
            for k,v in enumerate(A[j]): y[v]=A[j][(k+1)%len(A[j])]
            go(j+1,y)
    go(0,list(range(n))); return out
def fails(b,a,i,F):
    cb,ca=core(b,F),core(a,F); w=lambda L,X:max(rank(L,i,z[i]) for z in X)
    return cb and ca and w(a,ca)>w(b,cb)
def shrink(b,a,i,F):
    ch=True
    while ch:
        ch=False
        for v in range(n):
            for o in list(a[v]):
                a2=[[x for x in l if (u,x)!=(v,o)] for u,l in enumerate(a)]; b2=[[x for x in l if (u,x)!=(v,o)] for u,l in enumerate(b)]
                if fails(b2,a2,i,F): a,b=a2,b2; ch=True
    return b,a
t=time.time(); it=0; perms=list(G); start={}
# normaliser: relabel clauses by all permutations that normalise G
norm=[p for p in itertools.permutations(range(n)) if all(tuple(p[g[p.index(x)]] for x in range(n)) in G for g in gens)] if n<=9 and len(G)>1 else perms
print('n',n,'group order',len(G),'orbits',no,'normaliser',len(norm),flush=True)
while time.time()-t<LIM:
    if not S.solve(): print('UNSAT after',it,'candidates',round(time.time()-t),'s'); break
    M=S.get_model(); F={c for c in C if M[orb[c]-1]>0}
    if it<4: print('candidate',len(F),round(time.time()-t,1),flush=True)
    r=None
    for i in range(n):
        if any(g[i]<i for g in G): continue
        r=quick=None
        r=Fam(n,sorted(F)).fail(i) if len(F)<120 else None
        if r: break
    if not r and len(F)>=120:       # dense: look inside random small subsets of the union digraph first
        import random
        for q in range(3000):
            P=random.sample(sorted(F),2); U={e for c in P for e in arcs(c)}; L=[[o for v2,o in U if v2==v] for v in range(n)]
            cy=[c for c in cycles(L) if c in F]
            if len(cy)>14: continue
            f=Fam(n,cy)
            for i in range(n):
                r=f.fail(i)
                if r: break
            if r: break
    if not r: print('NO FAILURE FOUND, |F| =',len(F),sorted(F)[:60],flush=True); break
    b,a=shrink(r[0],r[1],i,F); assert fails(b,a,i,F)
    cl=[(c,c in F) for c in cycles([sorted(set(a[v])|set(b[v])) for v in range(n)])]; it+=1
    ch=True                            # drop cycles whose status does not matter (all completions of the dropped ones are checked)
    keep=list(cl); drop=[]
    for x in sorted(cl,key=lambda x:-len(x[0])):
        d=[y[0] for y in drop]+[x[0]]
        if len(d)>8: break
        K=[y for y in keep if y!=x]
        if all(fails(b,a,i,{y[0] for y in K if y[1]}|{c for k,c in enumerate(d) if m>>k&1}) for m in range(1<<len(d))): keep=K; drop.append(x)
    for p in norm: S.add_clause(sorted({(-1 if s else 1)*orb[act(p,c)] for c,s in keep}))
    if it<4 or it%50==0: print(it,'|F|',len(F),'clause',keep,round(time.time()-t),flush=True)
else: print('time limit after',it,'candidates, no counterexample')
