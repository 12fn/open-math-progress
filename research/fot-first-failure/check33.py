"""Two label-containing cores and 31 active parts. Exact certificate."""
from itertools import combinations
from math import comb
from data31 import B

A={0,1,2,3,4,5,6,7,8,18,19,20,21,22,23,24,25,26,27,28,29,
   48,49,50,54,55,56,60,61,62,63,64,65,68,70,71,73}
C={8,2,13,22,3,23,12,10,5,20}

def certificate(n,B,A,C,first_hole):
    V=set(range(n))
    assert C<=V
    if first_hole is not None: assert C<=set(range(first_hole))
    assert len(set(B))==len(B)
    assert all(b<=V and len(b)==4 for b in B)
    labels=set(range(len(B)))
    assert A<=labels
    L=[{h for h,b in enumerate(B) if i in b} for i in range(n)]
    for i,j in combinations(range(n),2):
        if first_hole is None:
            assert len(L[i]&L[j])==int(not(i//16==j//16 and j-i==8))
        else: assert len(L[i]&L[j])==int(i<first_hole)
    def out(i):
        if first_hole is None: return {i+8} if i%16<8 else set()
        if i<first_hole:return set()
        return {j for j in range(first_hole,n) if 1<=(j-i)%(n-first_hole)<=(n-first_hole-1)//2}
    costs=[0,1]
    patterns=0
    for i in range(n):
        c=4+(i in C)
        assert min(len(L[i]&A),len(L[i]-A))>=c
        sizes=set()
        for D in combinations(L[i],c-1):
            kept=L[i]-set(D)
            assert kept&A and kept-A
            calls=out(i)|set().union(*(B[h]-{i} for h in D))
            assert i not in calls
            assert all(i==j or j in calls or i in out(j) or not kept.isdisjoint(L[j])
                       for j in V)
            sizes.add(len(kept)+len(calls))
            patterns+=1
        assert len(sizes)==1
        costs.append(sizes.pop())
    # With m>=2 labels, covering m-1 active parts requires m>=12.
    assert all(comb(m,2)<6*(m-1) for m in range(2,12))
    checked=0
    for ex in combinations(range(n),4):
        S=labels.copy()
        for i in C.difference(ex):
            S.difference_update(L[i])
        while len(S)>=12:
            old=len(S)
            for i in V.difference(ex):
                if len(S&L[i])<4:
                    S.difference_update(L[i])
            assert len(S)<old,ex
        checked+=1
    assert checked==comb(n,4)
    k=max(n+2+max(costs),len(A),len(labels-A)+1,2*max(costs)+1)
    print(n+2,"parts",len(B),"blocks",patterns,"patterns",checked,"exception sets",
          "cost",sum(costs),"target",comb(n+2,2),"k >=",k)
    return costs
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    costs=certificate(31,B,A,C,24)
    assert len(B)==74 and len(A)==37
    assert sum(costs)==524
