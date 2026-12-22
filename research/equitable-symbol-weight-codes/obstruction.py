"""Exhaust a necessary single-row packing at 19 using only expanded blocks."""
from pathlib import Path
from collections import Counter
from itertools import combinations

def prove(words):
    if len(words)!=95 or any(len(w)!=94 or set(w)!=set(range(19)) for w in words):
        raise ValueError('shape')
    counts=Counter()
    candidates=[]
    seen=set()
    for i,column in enumerate(zip(*words)):
        cells=[tuple(j for j,a in enumerate(column) if a==b) for b in range(19)]
        if any(len(c)!=5 for c in cells):raise ValueError('partition')
        for block in cells:
            counts.update(combinations(block,2))
            seen.add(block)
        if i>=76:candidates.append(cells)
    if len(seen)!=1786 or len(counts)!=4465 or set(counts.values())!={4}:raise ValueError('design')
    remain=[5-w[:76].count(0) for w in words]
    if min(remain)<0:raise ValueError('prefix')
    # Each bit means that a particular block is still available.
    allbits=(1<<(19*18))-1
    incident=[0]*95
    choice=[]
    for i,cells in enumerate(candidates):
        for b in cells:
            for x in b:incident[x]|=1<<len(choice)
            choice.append(b)
    for x,cap in enumerate(remain):
        if not cap:allbits &= ~incident[x]
    visited=0
    def visit(bits,columns):
        nonlocal visited
        visited+=1
        if not columns:return True
        subset=-1
        for z in columns:
            opts=bits & z
            if not opts:return False
            if subset<0 or opts.bit_count()<subset.bit_count():
                subset=opts
                selected=z
        other=columns-{selected}
        while subset:
            low=subset & -subset
            subset-=low
            B=choice[low.bit_length()-1]
            child=bits
            for x in B:
                remain[x]-=1
                if not remain[x]:child &= ~incident[x]
            if visit(child,other):return True
            for x in B:remain[x]+=1
        return False
    if visit(allbits,{((1<<19)-1)<<(19*i) for i in range(18)}):
        raise RuntimeError('found a packing, no obstruction established')
    return visited

if __name__=="__main__":
    W=[list(map(int,line.split())) for line in Path('near19.txt').read_text().splitlines()]
    print('19 no completion of row zero with fixed first 76 columns.',prove(W),'nodes')
    W[0][76]=(1+W[0][76])%19
    try:prove(W)
    except ValueError as e:
        if str(e)!='partition':raise
        print('obstruction checker rejected mutation')
    else:raise RuntimeError('accepted mutation')
