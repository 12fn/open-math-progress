"""STRONGER, SIMPLER WITNESS. Three agents B=(7,13), C=(12,13), D=(12,13); a second (7,13) agent A joins.
Both markets have exactly one competitive profile, and B's disutility rises 175/36 -> 5."""
from solver import *
s=equilibria([(F(7),F(13)),(F(12),F(13)),(F(12),F(13))])
b=equilibria([(F(7),F(13)),(F(7),F(13)),(F(12),F(13)),(F(12),F(13))])
print('BCD ',[(sorted(map(str,p)),list(map(str,U))) for U,p in s.items()])
print('ABCD',[(sorted(map(str,p)),list(map(str,U))) for U,p in b.items()])
assert len(s)==len(b)==1
U3,=s; U4,=b
assert U3[0]==F(175,36) and U4==(5,5,5,5) and U4[1]>U3[0]
# explicit allocations, checked against Definition 4 directly
def check(rows,p,z):
    assert sum(p)==len(rows) and all(sum(x[k] for x in z)==1 for k in (0,1))
    for u,x in zip(rows,z):
        assert min(x)>=0 and p[0]*x[0]+p[1]*x[1]==1
        assert u[0]*x[0]+u[1]*x[1]==min(u[0]/p[0],u[1]/p[1])
check([(F(7),F(13))]+[(F(12),F(13))]*2,(F(36,25),F(39,25)),[(F(25,36),F(0))]+[(F(11,72),F(1,2))]*2)
check([(F(7),F(13))]*2+[(F(12),F(13))]*2,(F(7,5),F(13,5)),[(F(1,2),F(3,26))]*2+[(F(0),F(5,13))]*2)
# all-distinct ratios version (an open set of cost matrices works)
R=[(F(30),F(70)),(F(35),F(65)),(F(48),F(52)),(F(60),F(40))]
s=equilibria(R[1:]); b=equilibria(R); assert len(s)==len(b)==1
print('distinct: B from',str([*s][0][0]),'to',str([*b][0][1])); assert [*b][0][1]>[*s][0][0]
# 2 -> 3 agents: is there any one-entry or whole-lattice obstruction?  exact grid, ties allowed
def prof(U,m):
    n=len(m); th=[n*U[i] for i in m]
    ps=[t for t in set(th)|{F(k) for k in range(1,n)} if sum(x<t for x in th)<=t<=sum(x<=t for x in th)]
    return [{i:min(U[i]/t,(1-U[i])/(n-t)) for i in m} for t in ps]
from itertools import combinations_with_replacement as CR
bad=0;tot=0
for q in (12,30,42):
    for c in CR(range(1,q),3):
        U=[F(x,q) for x in c]; tot+=1
        full=prof(U,(0,1,2)); pairs={m:prof(U,m) for m in combinations(range(3),2)}
        if not any(all(any(all(v[i]<=w[i] for i in m) for w in W) for m,W in pairs.items()) for v in full): bad+=1
print('three agents in total, grids 12,30,42:',tot,'matrices, obstructions',bad)
