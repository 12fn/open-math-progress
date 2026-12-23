"""Program 1: all 6-point sets on the unit sphere of R^3 with exactly two inner products a != b.
Route: eigenvalues.  M = (1-b)I + bJ + (a-b)A has rank <= 3, so A has an eigenvalue
lam = -(1-b)/(a-b) with at least 2 independent eigenvectors orthogonal to (1,..,1).
Both signs of a-b are covered because G and its complement both occur in the list of 156 graphs;
we therefore take a > b; then a < 1 gives lam < -1.   Exact arithmetic (sympy).  Needs networkx, sympy."""
import sympy as sp, networkx as nx
x=sp.Symbol('x')
def solve(G):
    n=6; A=sp.Matrix(n,n,lambda i,j:int(G.has_edge(i,j))); J=sp.ones(n,n); one=sp.ones(n,1); out=[]
    for fac,m in sp.factor_list(A.charpoly(x).as_expr())[1]:
        if m<2: continue
        if sp.degree(fac,x)>2: raise SystemExit("squared cubic: its eigenspaces would fill R^6, impossible inside the 5-space")
        for lam in sp.roots(fac,x):
            if not (lam.is_real and lam<-1): continue      # a<1 gives lam<-1
            N=(sp.eye(n)-A/lam).applyfunc(sp.radsimp)
            # M/(1-b) = N + tJ with t=b/(1-b);  all 4x4 minors are linear in t (rank-one update)
            t=sp.Symbol('t'); sols=None
            from itertools import combinations
            gen=False
            for R in combinations(range(n),4):
                for C in combinations(range(n),4):
                    if C<R: continue
                    S=N.extract(list(R),list(C)); d0=sp.radsimp(sp.expand(S.det())); d1=sp.radsimp(sp.expand((S+sp.ones(4,4)).det()))-d0; d1=sp.radsimp(sp.expand(d1))
                    if d1==0 and d0==0: continue
                    s=set() if d1==0 else {sp.radsimp(sp.expand(-d0/d1))}
                    sols=s if sols is None else {u for u in sols if any(sp.radsimp(sp.expand(u-v))==0 for v in s)}
                    if not sols: break
                if sols==set(): break
            if sols is None: raise SystemExit('one-parameter family: treat by hand')
            for tv in sols:
                if tv==-1: continue            # b infinite
                b=sp.radsimp(sp.simplify(tv/(1+tv))); a=sp.radsimp(sp.simplify(b-(1-b)/lam))
                if not(-1<=b<1 and -1<=a<1): continue
                M=(1-b)*sp.eye(n)+b*J+(a-b)*A
                cp=sp.Poly(M.charpoly(x).as_expr(),x).all_coeffs()
                # PSD iff coefficients alternate in sign (all roots real)
                if all(sp.N((-1)**i*c,40)>=-1e-30 for i,c in enumerate(cp)): out.append((a,b))
    return out
if __name__=='__main__':
    from networkx.generators.atlas import graph_atlas_g
    L=[G for G in graph_atlas_g() if G.number_of_nodes()==6]; assert len(L)==156
    tot=0
    for G in L:
        for a,b in solve(G):
            tot+=1; print(tot,'edges',G.number_of_edges(),'degrees',sorted((d for _,d in G.degree()),reverse=True),'a =',a,' b =',b,' edge list',sorted(G.edges()))
    print('sets found:',tot)
