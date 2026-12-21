# Positive control for the cover_sat CNF: 34-vertex graph with known blocks partly fixed.
# blocks fixed by assumption; solver must find a full verified decomposition.
import itertools,random
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from cover_sat import residual,k4s
L=[list(map(int,l.split())) for l in open('../base/cert/34.txt')]
n=L[0][0];E=L[1:52];B=[tuple(sorted(b)) for b in L[52:]]
adj=[[] for _ in range(n)]
for a,b in E: adj[a].append(b);adj[b].append(a)
H=residual(adj);bl=k4s(H);pos={b:i+1 for i,b in enumerate(bl)}
assert all(b in pos for b in B)
edges={}
for i,b in enumerate(bl):
    for p in itertools.combinations(b,2): edges.setdefault(p,[]).append(i+1)
for fix in (50,40):
    pool=IDPool(start_from=len(bl)+1)
    with Solver(name='cadical153') as s:
        for v in edges.values():
            for c in CardEnc.equals(lits=v,bound=1,vpool=pool,encoding=EncType.ladder).clauses: s.add_clause(c)
        assum=[pos[b] for b in random.Random(fix).sample(B,fix)]
        ok=s.solve(assumptions=assum);mod=s.get_model()
        ch=[bl[i] for i in range(len(bl)) if mod[i]>0]
        cov=[p for b in ch for p in itertools.combinations(b,2)]
        print('fixed',fix,'of 68: sat',ok,'blocks',len(ch),'exact', sorted(cov)==sorted(edges))
