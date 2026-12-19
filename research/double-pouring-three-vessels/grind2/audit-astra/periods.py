"""Check coverage by incompatible pairs between rows. No CRT merges."""
from collections import Counter,defaultdict
from functools import lru_cache
from math import gcd
from data import records,cases4,cases8

stats=Counter()
def conflict(groups):
    # If an exponent exists, every group has a representative and
    # the representatives agree pairwise modulo each pair's gcd.
    stats['nodes']+=1
    if not groups:return False
    short=min(range(len(groups)),key=lambda i:len(groups[i]))
    rest=groups[:short]+groups[short+1:]
    for m,r in groups[short]:
        restricted=[]
        for g in rest:
            possible=[(p,x) for p,x in g if (x-r)%gcd(p,m)==0]
            if not possible:break
            if all(m%p for p,x in possible):restricted.append(possible)
            # If p|m and x=r mod p, any solution with this (m,r)
            # automatically satisfies this group.
        else:
            if not conflict(restricted):return False
    return True

@lru_cache(None)
def period(h):
    j=1
    while pow(16,j,h)!=1:j+=1
    return j

def load():
    tables=defaultdict(list)
    entries=iter(open('families.out'))
    for name,index,(mode,L,R,a,p,d) in records():
        if p:
            size,*numbers=map(int,next(entries).split())
            assert len(numbers)==2*size
            if name=='chains':continue
            row=defaultdict(set)
            for h,x in zip(numbers[0::2],numbers[1::2]):
                assert h<2**28
                if gcd(h,x)==1:row[h].add(x)
        else:
            row={a:{0}}
        tables[name,index].append((bool(p),row))
    assert not list(entries)
    return tables

def affine(rows,A,B,u,c):
    groups=[]
    for normal,row in rows:
        alternatives=set()
        for h,excluded in row.items():
            length=period(h)
            for t in range(length):
                # Evaluate n/2^M from its affine expression modulo h.
                b=(A*pow(c,-1,h)+B*pow(2,-u-4*t,h))%h
                if (b in excluded)==normal:
                    alternatives.add((length,t))
        groups.append(alternatives)
    return conflict(groups)

def index_row(normal,row,u):
    # Index by D. Given an exponent t and required residue b, the
    # permissible D are a single residue mod 5h. For factor rows
    # b must be nonzero. Explicitly include all h-1 possibilities.
    records=[]
    for h,excluded in row.items():
        modulus=5*h
        length=period(modulus)
        index=defaultdict(list)
        for t in range(length):
            scale=pow(2,u+4*t,modulus)
            for b in (excluded if normal else range(1,h)):
                index[(28*scale-5*b*scale)%modulus].append((length,t))
        records.append((modulus,index))
    return records

def edge(rows):
    total=0
    for u in range(4):
        fs=[index_row(normal,row,u) for normal,row in rows]
        for D in range(1,327680,2):
            if D%5!=28*2**u%5:continue
            total+=1
            groups=[]
            for row in fs:
                alt=[]
                for mod,byD in row:alt.extend(byD.get(D%mod,()))
                if not alt:
                    stats['empty at root']+=1
                    break
                if (1,0) not in alt:groups.append(alt)
            else:
                assert conflict(groups),D
        print('mu',u,'cumulative',total,dict(stats),flush=True)
    assert total==131072
if __name__=='__main__':
    tables=load()
    for name,cases,c in [('affine',cases4,16),('five',cases8,64)]:
        for i,(A,B,u) in enumerate(cases):
            assert affine(tables[name,i],A,B,u,c),(name,i)
        print(name,'verified',len(cases),dict(stats),flush=True)
        stats.clear()
    edge(tables['edge',None])
