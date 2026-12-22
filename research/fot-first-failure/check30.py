"""Build the 30-part templates and emit the incidence input to check30.cpp."""
from itertools import combinations

FULL={4,10,12,14,17}
MIX={7,11,13,19,22}
V=set(range(27))
def translate(x,y):
    return sum(((x//p+y//p)%3)*p for p in (1,3,9))

def generate():
    blocks=[frozenset(translate(x,y) for x in K)
            for K in [(0,1,3,9),(0,4,14,24)] for y in range(27)]
    triples={frozenset(translate(x,y) for x in (0,17,22)) for y in range(27)}
    blocks+=sorted(triples,key=sorted)
    return blocks

def main():
    B=generate()
    assert len(set(B))==len(B)==63
    assert all(b<=V and len(b)==4-(h>=54) for h,b in enumerate(B))
    L=[{h for h,b in enumerate(B) if i in b} for i in range(27)]
    for i,j in combinations(range(27),2): assert len(L[i]&L[j])==1
    assert FULL.isdisjoint(MIX)
    colors=[set(range(27)),set(range(27,54)),set(range(54,63))]
    cost=[0,1,2]
    patterns=0
    rows=[]
    for i in range(27):
        assert [len(l&L[i]) for l in colors]==[4,4,1]
        kind=2 if i in FULL else 1 if i in MIX else 0
        cost.append((15,17,18)[kind])
        rows.append([kind]+sorted(L[i]))
        for r in range(10):
            for drop in combinations(L[i],r):
                kept=L[i].difference(drop)
                # The subset can be avoided if it is itself an allowed deletion.
                deletable=(r<=3 or (r==4 and (kind==2 or
                           (kind==1 and all(kept&c for c in colors[:2])))))
                if not deletable: continue
                patterns+=1
                active=set().union(*(B[h]-{i} for h in drop))
                extra={j for j,c in enumerate(colors) if not kept&c}
                assert all(j in active or kept&L[j] for j in V-{i})
                assert all(j in extra or kept&c for j,c in enumerate(colors))
                assert len(kept)+len(active)+len(extra)<=cost[-1]
    assert sum(cost)==433 and max(cost)==18
    assert min(48-a-len(c) for a,c in enumerate(colors))>=0
    # Only data are sent to stdout.
    for row in rows: print(*row)
    import sys
    print('cost',sum(cost),'minimum k used',30+max(cost),'patterns',patterns,file=sys.stderr)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    main()
