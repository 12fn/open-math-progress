"""Exact check of the symbolic edge templates and the rounded cover certificate."""
from itertools import combinations
from fractions import Fraction as Q

def cyclic37():
    starters = [(0,21,34,35),(0,22,28,33),(0,12,20,30)]
    return [frozenset((x+c)%37 for x in s) for s in starters for c in range(37)]

def space40():
    from itertools import product
    pts = sorted(v for v in product(range(3),repeat=4) if any(v) and next(x for x in v if x)==1)
    def point(v):
        return pts.index(tuple((next(x for x in v if x)*a)%3 for a in v))
    return sorted({frozenset([i,j]+[point(tuple((a+h*b)%3 for a,b in zip(pts[i],pts[j])))
                                  for h in [1,2]]) for i,j in combinations(range(len(pts)),2)},key=sorted)

def verify(n,blocks,c,reported,absorb=False):
    vertices = set(range(n))
    assert all(len(p)==4 and p<=vertices for p in blocks)
    assert len(blocks)*12==n*(n-1)
    L = [{h for h,p in enumerate(blocks) if i in p} for i in range(n)]
    assert all(len(x)==(n-1)//3 for x in L)
    for i,j in combinations(range(n),2):
        assert len(L[i]&L[j]) == 1
    # Weight 1/4 on incidences, threshold c[i]/4. All subsets of weight
    # below threshold extend to a listed deletion of size c[i]-1.
    assert all(1<=c[i]<=4 and c[i]-1<=len(L[i]) for i in range(n))
    assert sum(1-Q(a,4) for a in c)<1
    assert all(sum(Q(1,4) for i in vertices if h in L[i])<=1 for h in range(len(blocks)))
    costs = []
    for i in range(n):
        sizes=set()
        for drop in combinations(L[i],c[i]-1):
            kept = L[i].difference(drop)
            calls = set().union(*(blocks[h] for h in drop))-{i}
            assert calls <= vertices-{i} and not kept.intersection(drop)
            # For each j, touch its entire core via a contact or retain the unique shared label.
            for j in vertices-{i}:
                assert j in calls or not kept.isdisjoint(L[j])
            sizes.add(len(kept)+len(calls))
        assert len(sizes)==1
        costs.append(sizes.pop())
    minimum=max(n+max(costs),2*max(costs)+1)
    if absorb:
        assert c[0]==1 and costs[0]==len(L[0])
        costs[0]-=len(L[0])
    assert sum(costs)==reported
    print(n,'cost',sum(costs),'saving',n*(n-1)//2-sum(costs),
          'k >=',minimum)
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    for t,blocks,cost in [(37,cyclic37(),666),(40,space40(),760)]:
        verify(t,blocks,[4]*t,cost)
        verify(t,blocks,[3]*3+[4]*(t-3),cost-6)
        verify(t,blocks,[1]+[4]*(t-1),cost-cost//t,True)
