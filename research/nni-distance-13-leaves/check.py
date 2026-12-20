"""Independent structural checks for the diameter census and labelled paths."""
import sys
import re
from ast import literal_eval
from collections import Counter
from pathlib import Path
from functools import cache
from math import comb

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def parse(line,colour=False):
    if colour:
        require(re.fullmatch('[a-z(),]+',line),'bad colour encoding')
        line=re.sub('[a-z]',lambda m:repr(m[0]),line)
    else:
        require(re.fullmatch('[0-9(),]+',line),'bad labelled tree')
    t=literal_eval(line)
    tokens=[]
    def visit(v):
        if type(v) is tuple:
            require(len(v)==2,'nonbinary tree')
            for x in v:
                visit(x)
        else:
            require(type(v) is (str if colour else int),'wrong leaf')
            tokens.append(v)
    visit(t)
    require(len(tokens)==12,'expected 12 leaves in addition to 0')
    if not colour:
        require(sorted(tokens)==list(range(1,13)),'invalid labelling')
    return t,tokens

def summary(file,pair_only=False):
    fields=Path(file).read_text().split()
    a,letters=parse(fields[0],True)
    b,other=parse(fields[1],True)
    require(sorted(letters)==sorted(other),'wrong target colours')
    def is_pair(v,x):
        return type(v) is tuple and (v==(x,x) or any(is_pair(w,x) for w in v))
    for x,m in Counter(letters).items():
        require(m==1 or (m==2 and is_pair(a,x)),'colour is not a source cherry')
    height=int(fields[2])
    bins=list(map(int,fields[3:]))
    if pair_only:
        require(not bins,'extra pair fields')
    else:
        require(len(bins)==height+1 and bins[0]==1 and min(bins)>0,'bad layer counts')
    return a,b,height,letters

def splitset(t):
    # The side of each internal split away from leaf zero.
    parts=set()
    def rec(v):
        if type(v) is int:
            return frozenset([v])
        s=rec(v[0]) | rec(v[1])
        if len(s)<12:
            parts.add(s)
        return s
    rec(t)
    require(len(parts)==10,'missing split')
    return parts

def path(file,walk,reverse=False):
    source,far,height,letters=summary(file,reverse)
    trees=[parse(row)[0] for row in Path(walk).read_text().splitlines()]
    if reverse:
        # Recolour the actual labels 1,...,12 from the other endpoint.
        # a covers 3,9, b covers 2,7 and c covers 1,8.
        letters='cbafhdbcaieg'
        trees.reverse()
    require(len(trees)==height+1,'path length')
    def code(t):
        if type(t) is tuple:
            return '('+''.join(sorted(map(code,t)))+')'
        return letters[t-1] if type(t) is int else t
    require(code(source)==code(trees[0]) and code(far)==code(trees[-1]),'endpoints')
    parts=list(map(splitset,trees))
    for i,(s,t) in enumerate(zip(parts,parts[1:]),1):
        require(len(s^t)==2,f'NNI failed at step {i}')
    print('ACCEPT labelled path of length',height)

# A skeleton is the adjacency list on just the internal nodes.
def signature(g):
    def rooted(i,p):
        return '('+''.join(sorted(rooted(j,i) for j in g[i] if j!=p))+')'
    return min(rooted(i,-1) for i in range(len(g)))

def shapes():
    layer={'()':[[]]}
    for n in range(1,11):
        new={}
        for g in layer.values():
            for i,adj in enumerate(g):
                if len(adj)<3:
                    h=[u.copy() for u in g]+[[i]]
                    h[i].append(n)
                    new[signature(h)]=h
        layer=new
    return set(layer)

def skeleton(t):
    g=[]
    def add(v,p):
        if type(v) is tuple:
            i=len(g)
            g.append([])
            if p>=0:
                g[p].append(i)
                g[i].append(p)
            for w in v:
                add(w,i)
    add(t,-1)
    return signature(g)

# Independent orbit-count sanity check on the sum of each census.
@cache
def fixed(r,s):
    """Labelled rooted binary trees fixed by r disjoint swaps and s fixed tips."""
    if 2*r+s==1:
        return 1
    z=0
    for i in range(r+1):
        for j in range(s+1):
            if 0<i+j<r+s:
                z+=comb(r,i)*comb(s,j)*fixed(i,j)*fixed(r-i,s-j)
    if s==0:
        z+=(2**r)*fixed(0,r)
    require(z%2==0,'nonintegral fixed count')
    return z//2

def count_orbits(pairs):
    z=sum(comb(pairs,i)*fixed(i,12-2*i) for i in range(pairs+1))
    require(z%(2**pairs)==0,'nonintegral orbit count')
    return z//(2**pairs)

def coverage(folder):
    need=shapes()
    heights=Counter()
    sizes=Counter()
    extreme={}
    groups={}
    total=0
    for i in range(1,len(need)+1):
        file=Path(folder)/f'{i}.txt'
        src,_,h,colours=summary(file)
        bins=list(map(int,file.read_text().split()[3:]))
        pairs=12-len(set(colours))
        require(count_orbits(pairs)==sum(bins),'wrong orbit count')
        sizes[(pairs,sum(bins))]+=1
        total+=sum(bins)
        extreme[i]=(h,bins[-1])
        groups.setdefault(pairs,[]).append(i)
        key=skeleton(src)
        require(key in need,'repeated or unknown shape')
        need.remove(key)
        heights[h]+=1
    require(not need,'uncovered shapes')
    print('ACCEPT all',sum(heights.values()),'shapes. Census totals require separate array checks.')
    print('Eccentricities',dict(heights))
    print('Sources by (pairs, slots)',dict(sizes))
    for k,ids in groups.items():
        require(ids==list(range(ids[0],ids[-1]+1)),'noncontiguous size group')
        print(f'{k} pairs, rows {ids[0]} through {ids[-1]}, eccentricities',dict(Counter(extreme[i][0] for i in ids)))
    print('Total slots',total)
    print('Maximal rows and their final counts',{i:k for i,(h,k) in extreme.items() if h==max(heights)})

if __name__=='__main__':
    try:
        if len(sys.argv)==4 and sys.argv[1]=='--reverse':
            path(sys.argv[2],sys.argv[3],True)
        elif len(sys.argv)==3:
            path(*sys.argv[1:])
        elif len(sys.argv)==2:
            coverage(sys.argv[1])
        else:
            raise ValueError('use check.py summary path OR check.py folder')
    except Exception as exc:
        sys.exit(f'REJECT: {exc}')
