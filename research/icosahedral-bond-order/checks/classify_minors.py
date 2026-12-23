"""Program 2 (independent of program 1): the same classification by elimination.
A Gram matrix is PSD of rank <= 3 iff it is PSD and every principal 4x4 minor vanishes.
Graphs are enumerated here directly (2^15 edge masks modulo S_6), the principal 4x4 minors are written as
polynomials in (a,b), and the common zeros with -1<=b<a<1 are found from a lexicographic Groebner basis.
Uses sympy only for polynomial algebra; no networkx, no eigenvalues."""
import sympy as sp
from itertools import combinations,permutations
a,b,z=sp.symbols('a b z'); V=range(6); P=list(combinations(V,2)); idx={p:i for i,p in enumerate(P)}
perms=[[idx[tuple(sorted((s[i],s[j])))] for i,j in P] for s in permutations(V)]
seen=bytearray(1<<15); reps=[]
for m in range(1<<15):
    if seen[m]: continue
    reps.append(m)
    for p in perms:
        q=0
        for i in range(15):
            if m>>i&1: q|=1<<p[i]
        seen[q]=1
assert len(reps)==156
cache={}
def minor(m,S):
    pat=tuple(m>>idx[p]&1 for p in combinations(S,2))
    if pat not in cache:
        M=sp.eye(4)
        for (i,j),v in zip(combinations(range(4),2),pat): M[i,j]=M[j,i]=a if v else b
        cache[pat]=sp.expand(M.det(method='berkowitz'))
    return cache[pat]
res=[]
for m in reps:
    if m in (0,(1<<15)-1): continue            # only one inner product occurs
    polys=sorted({minor(m,S) for S in combinations(V,4)},key=str)
    # saturate by (a-b)(1-a)(1-b) != 0
    Gb=sp.groebner(polys+[z*(a-b)*(1-a)*(1-b)-1],z,a,b,order='lex')
    if Gb.exprs==[1]: continue
    if not Gb.is_zero_dimensional: raise SystemExit(('positive-dimensional',m))
    uni=[g for g in Gb.exprs if g.free_symbols=={b}][0]
    for bv in sp.Poly(uni,b).real_roots():
        for av in {r for g in [[h for h in Gb.exprs if h.free_symbols<={a,b} and a in h.free_symbols][0]] for r in sp.Poly(g.subs(b,bv),a,extension=True).real_roots()}:
            if any(abs(sp.N(h.subs({a:av,b:bv}),50))>1e-30 for h in Gb.exprs if z not in h.free_symbols): continue
            if not(-1<=sp.N(bv,30)<sp.N(av,30)<1): continue
            import mpmath as mp; mp.mp.dps=40
            M=mp.matrix(6)
            for i in V:
                M[i,i]=1
            for i,p in enumerate(P):
                M[p[0],p[1]]=M[p[1],p[0]]=mp.mpf(str(sp.N(av if m>>i&1 else bv,40)))
            if min(mp.eigsy(M,eigvals_only=True))>-mp.mpf(10)**-25: res.append((m,sp.radsimp(av),sp.radsimp(bv)))
for m,av,bv in res:
    E=[P[i] for i in range(15) if m>>i&1]; print('edges',len(E),'degrees',sorted((sum(v in e for e in E) for v in V),reverse=True),'a =',av,' b =',bv,' edge list',E)
print('sets found:',len(res))
