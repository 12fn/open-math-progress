"""Produce plain support lists from base orbits and frame data."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import sys

def read(path):
    return [tuple(map(int,line.split())) for line in Path(path).read_text().splitlines()]

@lru_cache(None)
def cyclic(v,s):
    if s*(v-1)<4:
        return []
    (g,w,t), *bases = read(f'bases/{v}-{s}')
    A,B=v-w,s-t
    words = [(a+A,b+A,i+B,j+B) for a,b,i,j in cyclic(w,t)]
    for d in range(g):
        def shift(i,L):
            return i if i>=L else i-i%g+(i+d)%g
        for a,b,i,j in bases:
            words.append((shift(a,A),shift(b,A),shift(i,B),shift(j,B)))
    return words

def mul(x,y):
    p=0
    while y:
        if y&1: p ^= x
        x <<= 1
        if x&16: x ^= 19
        y >>= 1
    return p

def lift(words,V,S):
    for a,b,i,j in words:
        yield V[a],V[b],S[i],S[j]

def frame(v,s):
    r=2 if v==165 else 7
    # choose (s-v)/2 points with four S copies, leaving two at others
    h=(s-v)//2
    last = min(h,r)
    if r==2 and last==1: last=0
    lengths=[16]*5+[r]+([8] if v==191 else [])
    counts=[max(0,min(16,h-last-16*i)) for i in range(5)]+[last]
    if v==191: counts.append(max(0,h-last-80))
    V,S={},{}
    p=q=1
    for i,(length,count) in enumerate(zip(lengths,counts)):
        vset,sset=[0],[0]
        for j in range(length):
            V[i,j]=[p,p+1]
            p+=2
            width=4 if j<count else 2
            S[i,j]=list(range(q,q+width))
            q+=width
            vset+=V[i,j]
            sset+=S[i,j]
        inner=cyclic(len(vset),len(sset))
        used={u for a,b,i0,j0 in inner if 0 in (i0,j0) for u in (a,b)}
        z=min(set(range(len(vset)))-used)
        vset[0],vset[z]=vset[z],vset[0]
        yield from lift(inner,vset,sset)
    for x,y in product(range(16),repeat=2):
        block=[(i,x^mul(i,y)) for i in range(5)]
        if y<r: block.append((5,y))
        if v==191 and (x^mul(5,y))<8: block.append((6,x^mul(5,y)))
        block.sort(key=lambda u:-len(S[u]))
        a=sum(len(S[u])==4 for u in block)
        yield from lift(read(f'frames/{len(block)}-{a}'),
                        sum((V[u] for u in block),[]),sum((S[u] for u in block),[]))

def expand(root,use_frames):
    root.mkdir(exist_ok=True)
    for v in (23,27,31,35,39,45,47,53,55,57,59,61,63,65,67,165,175,191):
        for s in range(v,2*v,2):
            words=(frame if use_frames and v>100 else cyclic)(v,s)
            with (root/f'double{v}-{s}.txt').open('w') as f:
                for word in words: print(*word,file=f)

if __name__=='__main__':
    expand(Path(sys.argv[1] if len(sys.argv)>1 else 'certs'), '--frames' in sys.argv[2:])
