"""The four cases of p = 2 that Section 3 of PROOF.md leaves to a SAT solver. Needs the package python-sat.
usage: python3 equality_sat.py [solver]     (default cadical153; glucose4 also works; about 25 seconds)

Is there a graph H with n vertices in which any 2 vertices have a common neighbour, any q vertices have a common
non-neighbour outside, and vertex 0 has the smallest degree q+1? M = {1..q+1} are its neighbours. Each x in M has a
private vertex w(x) = q+1+x that is adjacent to x and to no other vertex of M."""
import sys,itertools,time
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
name=sys.argv[1] if len(sys.argv)>1 else 'cadical153'
def run(q,n,expect):
    m=q+1;top=0;e={}
    for i,j in itertools.combinations(range(n),2): top+=1;e[i,j]=e[j,i]=top
    S=Solver(name=name)
    for k,sg in ((2,1),(q,-1)):
        for T in itertools.combinations(range(n),k):
            cl=[]
            for w in range(n):
                if w in T: continue
                top+=1;cl.append(top)
                for t in T:S.add_clause([-top,sg*e[t,w]])
            S.add_clause(cl)
    for j in range(1,n):S.add_clause([e[0,j] if j<=m else -e[0,j]])
    for x in range(1,m+1):
        for y in range(1,m+1): S.add_clause([e[m+x,y] if x==y else -e[m+x,y]])
    for v in range(1,n):                      # q+1 <= degree <= n-2q (proved)
        L=[e[v,w] for w in range(n) if w!=v]
        for f,b in ((CardEnc.atmost,n-2*q),(CardEnc.atleast,m)):
            c=f(L,b,top_id=top,encoding=EncType.seqcounter);top=max(top,c.nv)
            for x in c.clauses:S.add_clause(x)
    for a in range(2*m+1,n-1):                # the other vertices: sorted by their neighbours in N
        eq=None
        for x in range(1,m+1):
            A,B=e[a,x],e[a+1,x];pre=[-eq] if eq else []
            S.add_clause(pre+[-A,B]);top+=1
            S.add_clause(pre+[A,B,top]);S.add_clause(pre+[-A,-B,top]);eq=top
    t=time.time();r=S.solve()
    print('q',q,'n',n,'degree',m,'exists' if r else 'impossible','' if r==expect else 'UNEXPECTED',flush=True)
    print('  seconds',round(time.time()-t,1),file=sys.stderr)
# the last line is a control: with 17 vertices and q = 3 such a graph exists
for a in ((3,12,False),(3,13,False),(4,16,False),(4,17,False),(3,17,True)): run(*a)
