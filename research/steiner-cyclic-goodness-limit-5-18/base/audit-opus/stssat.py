# SAT cross-check: is there an STS(21) all of whose blocks avoid every cyclic 7-window (natural order WLOG)?
from itertools import combinations
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
n=21
W=[frozenset((s+i)%n for i in range(7)) for s in range(n)]
legal=[T for T in combinations(range(n),3) if not any(set(T)<=w for w in W)]
by={}
for i,T in enumerate(legal):
    for p in combinations(T,2): by.setdefault(p,[]).append(i+1)
cl=[];top=len(legal)
for p,l in by.items():
    e=CardEnc.equals(l,1,top_id=top,encoding=EncType.pairwise); cl+=e.clauses
# control: same model with 6-windows must be SAT
s=Cadical153(bootstrap_with=cl); print("7-window model:", "SAT" if s.solve() else "UNSAT")
W6=[frozenset((s_+i)%n for i in range(6)) for s_ in range(n)]
legal6=[T for T in combinations(range(n),3) if not any(set(T)<=w for w in W6)]
by={}
for i,T in enumerate(legal6):
    for p in combinations(T,2): by.setdefault(p,[]).append(i+1)
cl=[]
for p,l in by.items(): cl+=CardEnc.equals(l,1,top_id=len(legal6),encoding=EncType.pairwise).clauses
s=Cadical153(bootstrap_with=cl); print("6-window control:", "SAT" if s.solve() else "UNSAT")
