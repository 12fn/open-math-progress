"""A packing on 34 vertices with a 7-point hole and a 35th part."""
from itertools import product,combinations

def design():
    V=list(product(range(3),repeat=3))
    zero=V[0]
    def add(a,b):
        return tuple((x+y)%3 for x,y in zip(a,b))
    def neg(a):
        return tuple((-x)%3 for x in a)
    def direction(a):
        return min(a,neg(a))
    K=[zero,V[1],V[3],V[9]]
    used={direction(add(x,neg(y))) for x,y in combinations(K,2)}
    rest=sorted({direction(x) for x in V[1:]}-used)
    assert len(used)==6 and len(rest)==7
    B=[frozenset(V.index(add(v,x)) for x in K) for v in V]
    for h,u in enumerate(rest,27):
        lines={frozenset([V.index(v),V.index(add(v,u)),V.index(add(v,neg(u)))]) for v in V}
        assert len(lines)==9
        B.extend(line|{h} for line in sorted(lines,key=sorted))
    return B

def check():
    B=design()
    assert len(set(B))==len(B)==90
    assert all(len(b)==4 and b<=set(range(34)) for b in B)
    C=B[0]
    hosted={p for p,b in enumerate(B) if b&C}
    L=[{p for p,b in enumerate(B) if i in b} for i in range(34)]
    assert all(len(row)==(11 if i<27 else 9) for i,row in enumerate(L))
    for i,j in combinations(range(34),2):
        assert len(L[i]&L[j])==int(i<27)
    def out(i):
        return set() if i<27 else {27+(i-27+h)%7 for h in range(1,4)}
    d=[]
    for i in range(34):
        assert len(L[i]&hosted)==(11 if i in C else 4)
        sizes=set()
        for drop in combinations(L[i],4 if i in C else 3):
            kept=L[i]-set(drop)
            assert kept&hosted
            calls=out(i)|set().union(*(B[p]-{i} for p in drop))
            assert i not in calls
            assert all(i==j or i in out(j) or j in calls or not kept.isdisjoint(L[j])
                       for j in range(34))
            sizes.add(len(kept)+len(calls))
        assert len(sizes)==1
        d.append(sizes.pop())
    assert len(hosted)==41 and all(B[p]&C for p in hosted)
    assert sum(d)==593 and max(d)==19
    print("parts 35, labels",len(B),"hosted",len(hosted),"cost",sum(d),
          "target",35*34//2,"minimum k used",max(len(hosted),35+max(d)))
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    check()
