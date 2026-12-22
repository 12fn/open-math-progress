"""Verify the packing, orientation, template costs and parity obstruction at t=36."""
from itertools import combinations

START = [(0,1,9,11),(18,19,27,29),
         (0,2,18,21),(0,3,23,35),(0,12,22,26),(0,16,24,29),
         (9,12,25,18),(9,10,21,27),(0,4,31,34),(9,13,33,34),(0,14,33,28)]

def blocks36():
    return [frozenset(x//9*9+(x+s)%9 for x in row) for row in START for s in range(9)]

def main():
    V=set(range(36))
    B=blocks36()
    assert len(set(B))==len(B)==99
    assert all(len(b)==4 and b<=V and len(b&set(range(18)))%2==0 for b in B)
    L=[{z for z,b in enumerate(B) if i in b} for i in range(36)]
    assert all(len(row)==11 for row in L)
    leave=[set() for i in V]
    for i,j in combinations(range(36),2):
        assert len(L[i]&L[j])<=1
        if not L[i]&L[j]:
            leave[i].add(j)
            leave[j].add(i)
    assert all(len(row)==2 for row in leave)
    successor={}
    for start in range(36):
        if start in successor:continue
        i=start
        prev=None
        while i not in successor:
            j=min(leave[i]-{prev})
            successor[i]=j
            prev,i=i,j
        assert i==start
    assert all((successor[i]==j)+(successor[j]==i)==1 for i in V for j in leave[i])
    h,j=0,18
    c=[4]*36
    c[h]=1
    c[j]=3
    # The available deficit is exactly four, and tight hit counts have odd
    # sum on the first half. Every selected label contributes even there.
    assert sum(4-x for x in c)==4
    assert sum(4-x for x in c[:18])%2==1
    original=[]
    for i in range(36):
        sizes=set()
        for drop in combinations(L[i],c[i]-1):
            kept=L[i]-set(drop)
            calls={successor[i]}|set().union(*(B[z]-{i} for z in drop))
            assert i not in calls
            assert all(k in calls or successor[k]==i or i==k or not kept.isdisjoint(L[k]) for k in V)
            if i==h: assert kept==L[h]
            sizes.add(len(kept)+len(calls))
        assert len(sizes)==1
        original.append(sizes.pop())
    assert max(original)==18
    cost=sum(original)-len(L[h])
    assert cost==629
    print("blocks",len(B),"cost before",sum(original),"cost after",cost,
          "target",36*35//2,"minimum k used",36+max(original))
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    main()
