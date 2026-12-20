"""Unconditional small-case results. No solver required to recheck."""
from pathlib import Path
import json
from graph import verify
from palettes import suite, candidates, histograms
from recheck import table
from collections import Counter

def star4(a,b,m):
    # Reimplement Section 2 from the tables for these small copy counts.
    # Odd m needs any balanced partition. Even m uses permuted triples.
    n=a*b
    if a%4:
        # Partition the odd-length half into balanced groups by a three-band
        # staircase then pairs of reversed bands.
        h=a//2
        groups=[]
        for i in range(h):
            j=(i+h//2)%h
            k=3*(h-1)//2-i-j
            half=[i,h+j,2*h+k]
            half.extend(l*h+(i if l%2 else h-1-i) for l in range(3,b))
            for s in (0,1):
                groups.append([(2*t+s,2*t+1-s,2*t+1-s) for t in half])
    else:
        # A small permutation witness as data, independent of stream/rank code.
        assert a in (4,8)
        groups=base(a)
        d=(n-3*a)//2
        bank=[(i,i+1-(4 if i%4==3 else 0),i+[2,2,-1,-3][i%4]) for i in range(d)]
        for i,row in enumerate(groups):
            groups[i]=[tuple(t+d for t in x) for x in row]
            for x in bank[i::a]:
                groups[i].extend([x,tuple(n-1-y for y in x)])
    # Odd-m graph: first make the t partition into balanced AB groups, no R,S.
    if m%2:
        groups=[]
        for i in range(a):
            start=[i,a+(i+a//2)%a,3*a-1-2*(i%(a//2))-(i>=a//2)]
            start.extend(l*a+(i if l%2 else a-1-i) for l in range(3,b))
            groups.append([(x,None,None) for x in start])
    for row in groups:
        for t,r,s in row:
            L=[t+1]
            for j in range(m):
                x=(j+1)*n+1
                y=(2*m-j)*n+1
                if m%2:
                    e=t if j%2 else n-1-t
                    L.extend([x+e,y+e])
                elif not j:L.extend([x+t,y+r])
                elif j+1==m:L.extend([m*n+1+2*(n-1-t),m*n+2+2*(n-1-s)])
                else:
                    e=t if j%2 else n-1-t
                    L.extend([x+e,y+n-1-e])
            yield L

def base(a):
    # Read a separately searched witness, validated below on the graph.
    return json.loads(Path(__file__).with_name('stars.json').read_text())[str(a)]

if __name__=='__main__':
    fresh={}
    for name in ['generated','more_generated']:
        for line in Path(__file__).with_name(name+'.jsonl').read_text().splitlines():
            a,b,m,rows=json.loads(line)
            assert (a,b,m) not in fresh
            fresh[a,b,m]=rows
    counts=Counter()
    for key in suite():
        a,b,m=key
        count=sum(1 for n in histograms(a) for _ in candidates(a,b,m,n))
        k=3 if count else 4
        if key in fresh:
            W=fresh.pop(key)
            counts['new SAT',k]+=1
        else:
            assert k==4
            W=star4(a,b,m)
            counts['rank',k]+=1
        C,T=verify(a,b,m,W,k)
        print(key,'survivors',count,'minimum',k,C)
        assert table(a,b,m)==k
    assert not fresh
    print(counts)
