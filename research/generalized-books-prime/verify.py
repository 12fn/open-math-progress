"""Run under Python 3 with assertions enabled. No dependencies."""
from math import gcd, prod
from pathlib import Path
assert __debug__
def check_book(m):
    natural=list(range(1,m+1))
    primes=[d for d in natural[1:] if not any(d%j==0 for j in range(2,d))]
    period=prod(p for p in primes if m%p)
    rows=[list(map(int,line.split())) for line in Path('rows'+str(m)).read_text().splitlines()]
    todo=set(range(1,period+1))
    columns={p:set() for p in [5,7,11]}
    for row in rows:
        assert sorted(row)==natural
        def checks(k):
            v=[k*m+x for x in row]
            return all(gcd(i,y)==1 for i,y in enumerate(v,1)) and all(
                gcd(x,y)==1 for x,y in zip(v,v[1:]))
        todo={k for k in todo if not checks(k)}
        if m==12:
            bad={}
            for p in primes:
                residues={x%p for i,x in enumerate(row,1) if i%p==0}
                residues.update(x%p for x,y in zip(row,row[1:]) if (x-y)%p==0)
                if p in [2,3]:
                    assert 0 not in residues
                else:
                    assert len(residues)==1
                    a=residues.pop()
                    assert a not in columns[p]
                    columns[p].add(a)
                    bad[p]=a
            print('12 offset classes',bad)
    assert not todo,(m,min(todo))
    print('width',m,'period',period,'rows',len(rows),'uncovered',len(todo))
    return period

def match(C,B):
    owner={}
    def augment(c,seen):
        for x in B:
            if x not in seen and gcd(c,x)==1:
                seen.add(x)
                if x not in owner or augment(owner[x],seen):
                    owner[x]=c
                    return True
        return False
    for c in C:assert augment(c,set())
    return {c:x for x,c in owner.items()}

def stars(n,m):
    centers=range(1,2*n,2)
    cycle=range(2*n+1,4*n,2)
    order=list(cycle[::2])+list(cycle[1::2])[::-1]
    layers=[match(centers,b) for b in [cycle,range(2,2*n+1,2),range(2*n+2,4*n+1,2)]]
    layers += [match(centers,range(k*n+1,k*n+n+1)) for k in range(4,m+2)]
    labels=list(centers)+[x for d in layers for x in d.values()]
    assert sorted(labels)==list(range(1,(m+2)*n+1))
    assert set(order)==set(layers[0].values())
    edges=list(zip(order,order[1:]+order[:1]))+[(c,d[c]) for c in centers for d in layers]
    assert len(edges)==len(labels) and all(gcd(x,y)==1 for x,y in edges)

print('total row residues',sum(check_book(m) for m in range(8,17)))
count=0
for n in range(3,24):
    for m in (2,3,8,9,14,15,16,17,33):
        stars(n,m)
        count+=1
print('cycle pendant stars reconstructed',count)
