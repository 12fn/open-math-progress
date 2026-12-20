"""Check orbit information using the shape census and two displayed pairs."""
from collections import defaultdict
from itertools import permutations, product
from math import factorial
from pathlib import Path
import sys
from check import coverage, parse, path, require, skeleton, splitset, summary

def types(sides):
    # Invariant under relabelling, including permutations moving leaf 0.
    groups=defaultdict(list)
    for x in range(13):
        groups[tuple(sorted(len(a) for a in sides if x in a))].append(x)
    return groups

def symmetries(A,B,C,D):
    # Count permutations taking (A,B) to (C,D).
    left,right=types(A),types(C)
    if {k:len(v) for k,v in left.items()}!={k:len(v) for k,v in right.items()}:
        return 0
    ids=[x for group in left.values() for x in group]
    n=0
    for images in product(*(permutations(right[k]) for k in left)):
        p=dict(zip(ids,[x for group in images for x in group],strict=True))
        def maps(source,target):
            return all(frozenset(p[x] for x in a) in target for a in source)
        if maps(A,C) and maps(B,D):
            n+=1
    return n

def orbit(s,t):
    u=frozenset(range(13))
    def halves(tree):
        sides=splitset(tree)
        return sides | {u-a for a in sides}
    A,B=map(halves,(s,t))
    require(A!=B,'identical trees')
    fixed=symmetries(A,B,A,B)
    flipped=symmetries(A,B,B,A)
    size,r=divmod(factorial(13),fixed+flipped)
    require(r==0,'stabilizer order')
    return fixed,flipped,size

def audit(folder,claim):
    folder=Path(folder)
    coverage(folder)
    periphery=set()
    index={}
    for i in range(1,67):
        row=folder/f'{i}.txt'
        src,_,h,_=summary(row)
        index[skeleton(src)]=i
        require(h<=24,'excess distance')
        if h==24:
            require(int(row.read_text().split()[-1])==1,'multiple farthest states')
            periphery.add(skeleton(src))
    values=[]
    for number,name in [(66,'diameter'),(64,'second')]:
        file=folder/f'{name}.path'
        path(folder/f'{number}.txt',file)
        trees=[parse(line)[0] for line in file.read_text().splitlines()]
        require(len(trees)==25,'wrong path length')
        s,t=trees[0],trees[-1]
        shapes={skeleton(s),skeleton(t)}
        pair_rows=index[skeleton(s)],index[skeleton(t)]
        require(pair_rows==((66,65) if number==66 else (64,64)),'wrong endpoint shapes')
        print('Endpoint rows',pair_rows)
        require(shapes<=periphery,'incorrect or repeated orbit')
        periphery-=shapes
        values.extend(orbit(s,t))
    require(not periphery,'uncovered extremal shape')
    values.append(sum(values[2::3]))
    require(list(map(int,Path(claim).read_text().split()))==values,'orbit sizes')
    print('ACCEPT two orbits of unordered pairs. Fixing, exchanging, orbit size, then total',*values)

if __name__=='__main__':
    try:
        audit(*sys.argv[1:])
    except Exception as e:
        sys.exit(f'REJECT: {e}')
