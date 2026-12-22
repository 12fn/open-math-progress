"""Standalone verification of the two partial codes and the degree repair."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter

def require(b):
    if not b:raise ValueError('bad ingredient')

def partial(q,W,L,H):
    require(len(W)==10 and all(len(w)==5 and all(0<=x<q for x in w) for w in W))
    for x,y in product(range(q),repeat=2):
        # Test receipt by scanning for the second letter after the first occurrence.
        count=sum(x in w and y in w[w.index(x)+1:] for w in W)
        require(count==int(x in L if x==y else tuple(sorted((x,y))) in H))

def test_mutations(check,rows):
    check(rows)
    for bad in [rows[:-1],rows[1:]+rows[1:2],[(0,)*5]+rows[1:]]:
        try:check(bad)
        except ValueError:continue
        raise RuntimeError('mutation survived')
    print('passed, 3 mutations rejected')

def odd_even():
    for label,q in [('odd',10),('even',20)]:
        rows=[tuple(map(int,line.split())) for line in Path('cert',label).read_text().splitlines()]
        if q==10:
            L=set(range(10))
            H=set(combinations(range(10),2))-{(0,1),(0,2),(0,3),(1,4),(1,5),(6,7),(8,9)}
        else:
            L={x for x in range(20) if x%4 in (0,1)}
            H={tuple(sorted((x,y))) for w in rows for x,y in combinations(w,2) if x!=y}
            require(rows==[tuple((a+4*i)%20 for a in w) for i in range(5)
                             for w in [(0,1,5,2,0),(1,10,1,13,9)]])
        require(len(H)==(38 if q==10 else 40))
        require(all(sum(i in e for e in H)%2==int(q==20 and i in L) for i in range(q)))
        print(label,len(H),end=' ')
        test_mutations(lambda w:partial(q,w,L,H),rows)

def repair(W):
    require(len(W)==11)
    actual=Counter(p for w in W for p in combinations(w,2))
    require(actual==Counter((x,y) for x,y in product(range(11),repeat=2) if x!=y))

def auxiliary(groups):
    require(len(groups)==13 and all(len(s)==11 for s in groups))
    require(all(len(a&b)<=1 for a,b in combinations(groups,2)))
    require(Counter(x for s in groups for x in s)==Counter([None]+list(range(71))*2))

def repair_test():
    print('K11',end=' ')
    test_mutations(repair,[tuple((i+x)%11 for x in (0,1,6,3,10)) for i in range(11)])
    edges=sorted(set(combinations(range(13),2))-{(0,1),(0,2)}-{(i,i+1) for i in range(3,13,2)})
    groups=[{j for j,e in enumerate(edges) if i in e} for i in range(13)]
    groups[0].add(None)
    auxiliary(groups)
    try:auxiliary(groups[1:]+groups[1:2])
    except ValueError: print('degree repair passed, mutation rejected')
    else:raise RuntimeError('mutation survived')

if __name__=='__main__':
    odd_even()
    repair_test()
