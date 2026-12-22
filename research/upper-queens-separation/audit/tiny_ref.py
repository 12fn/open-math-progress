# definition-level check: legality and minimum pawns by raw subset search, all queen sets, n<=4
import itertools
from steps import attacks,place
for n in(1,2,3,4):
    S=[(y,x) for y in range(1,n+1) for x in range(1,n+1)]; tot=0
    for m in range(1,((n+1)//2)**2+2):
        if m>n*n: break
        mine=dict(place(n,m)) if m<=((n+1)//2)**2 else {}
        seen=0
        for Q in itertools.combinations(S,m):
            Q=frozenset(Q); E=[s for s in S if s not in Q]
            if attacks(n,Q,set(E)): assert Q not in mine; continue
            for t in range(len(E)+1):
                if any(not attacks(n,Q,set(P)) for P in itertools.combinations(E,t)): break
            assert mine[Q]==t; seen+=1
        assert seen==len(mine); tot+=seen
    print(n,tot,'ok')
