"""Theorem C / Conjecture 10.1 check.  For a full-leak model, forest scaling: each r outside T=In u Out picks one edge r->p(r) on a shortest
path to T and d_r = d_p(r) * a_{p(r),r}, so that rescaled edge becomes 1.  Exact test at an integer point:
 differentials of all rescaled entries lie in the span of the differentials of c  <=>  dim c = |E|+|T|.
Also: rank of the path/cycle monomials equals |E|+|T| when G is strongly input-output connected (one output) or strongly connected (one input).
Usage: check_scaling.py n SEED"""
import sys, itertools, random, collections
from flint import fmpq, fmpq_mat
n=int(sys.argv[1]); rnd=random.Random(int(sys.argv[2])); P=[(j,i) for j in range(n) for i in range(n) if i!=j]
def reach(E,tgt):
    S=set(tgt); ch=True
    while ch:
        ch=False
        for j,i in E:
            if i in S and j not in S: S.add(j); ch=True
    return S
def paths(E,s,t):
    out=[]
    def go(v,vis,es):
        if v==t and es: out.append(tuple(es)); return
        for e in E:
            if e[0]==v and (e[1] not in vis or e[1]==t): go(e[1],vis|{e[1]},es+[e])
    go(s,{s},[]); return out
def mm(X,Y): return [[sum((X[i][k]*Y[k][j] for k in range(n)),fmpq(0)) for j in range(n)] for i in range(n)]
C=collections.Counter()
for m in range(2**len(P)):
    E=[P[k] for k in range(len(P)) if m>>k&1]
    for kind in ('one output','one input'):
        for r in range(1,n+1):
            for S in itertools.combinations(range(n),r):
                In,Out=(S,(0,)) if kind=='one output' else ((0,),S)
                if kind=='one input' and r==1: continue
                if n==4 and rnd.random()>.12: continue
                if any(len(reach(E,[o]))<n for o in Out): continue
                T=set(In)|set(Out)
                Gp=E+[(o,i) for o in Out for i in In if o!=i]; sio=all(len(reach(Gp,[v]))==n for v in range(n)); sc=all(len(reach(E,[v]))==n for v in range(n))
                if kind=='one input' and not sc: continue
                var=[(i,j) for j,i in E]+[(v,v) for v in range(n)]; pos={v:k for k,v in enumerate(var)}
                A=[[fmpq(0)]*n for _ in range(n)]
                for i,j in var: A[i][j]=fmpq(rnd.randint(1,2000))
                pw=[[[fmpq(int(i==j)) for j in range(n)] for i in range(n)]]
                for _ in range(n): pw.append(mm(pw[-1],A))
                J=[[pw[k-1][y][x] for x,y in var] for k in range(1,n+1)]
                for o in Out:
                    for i in In:
                        for k in range(1,n): J.append([sum((pw[q][o][x]*pw[k-1-q][y][i] for q in range(k)),fmpq(0)) for x,y in var])
                rk=fmpq_mat(J).rank(); D=len(E)+len(T); assert rk<=D; mx=rk==D
                # logarithmic differentials of the forest scaling
                f={t:[0]*len(var) for t in T}
                while len(f)<n:
                    j,i=next(e for e in E if e[0] not in f and e[1] in f); f[j]=f[i][:]; f[j][pos[i,j]]+=1
                X=[]
                for i,j in var:
                    w=[a-b for a,b in zip(f[i],f[j])]; w[pos[i,j]]+=1; X.append(w)          # exponent of d_i a_ij / d_j
                assert all(not any(X[pos[i,j]]) for i,j in var if i!=j and X[pos[i,j]]==[0]*len(var))
                assert fmpq_mat(X).rank()==D and max(map(max,X))>=0
                lg=[[fmpq(w[k])/A[var[k][0]][var[k][1]] for k in range(len(var))] for w in X]
                inspan=fmpq_mat(J+lg).rank()==rk
                assert inspan==mx; C[kind,'tested']+=1; C[kind,'maximal']+=mx; C[kind,'maximal, not strongly io connected']+=mx and not sio
                if sio:
                    pc=[p for i in In for o in Out if i!=o for p in paths(E,i,o)]+[p for v in range(n) for p in paths(E,v,v)]
                    rows=[[int((x,y)[::-1] in p) for x,y in var] for p in pc]+[[int(x==y==v) for x,y in var] for v in range(n)]
                    assert fmpq_mat(rows).rank()==D; C[kind,'path/cycle rank tested']+=1
print("n",n,dict(C),"no failure")
