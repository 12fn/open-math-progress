"""Verifier for local completions. Tables are tuples of ONE record per
glued face pair. Each record lists the matching corners in face order,
then the opposite corners. No search software imports."""
from itertools import permutations, combinations, product
from topology import require

V=range(4)
edges=list(combinations(V,2))
base=(0,1,2,3)
def even(p):
    # sign by Vandermonde
    s=1
    for a,b in edges:s*=p[b]-p[a]
    return s>0
positive=[p for p in permutations(V) if even(p)]
def facet(i,p):
    return (i,p[-1])

def free(m,U):
    return set(product(range(m),V))-{facet(i,p) for pair in U for i,p in pair}

def stars():
    # Label the five sectors in cyclic order. For each, give a map from
    # formal coordinates (tail,head,previous,next) to local coordinates.
    def visit(labels,unused,U):
        if len(labels)==6:
            yield len(unused),U
            return
        h,a=labels[-1]
        exit=(h,(a[0],a[1],a[3],a[2]))
        if len(labels)==5:
            choices=[labels[0]]
        else:
            choices=[(i,q) for i,es in enumerate(unused) for q in positive
                     if tuple(sorted(q[:2])) in es]+[(len(unused),base)]
        for i,q in choices:
            arrival=(i,q)
            if facet(*exit)==facet(*arrival):continue
            # Check an old map by comparing the three vertex images.
            old=False
            legal=True
            for pair in U:
                for (u,p),(v,r) in [pair,pair[::-1]]:
                    if facet(u,p)==facet(*exit):
                        old=True
                        if v!=i or tuple(r[p.index(z)] for z in exit[1])!=q:
                            legal=False
                    elif facet(u,p)==facet(*arrival) and facet(v,r)!=facet(*exit):
                        legal=False
            if not legal:continue
            es=list(unused)
            if i==len(es):es.append(set(edges))
            es[i]=es[i]-{tuple(sorted(q[:2]))}
            yield from visit(labels+[arrival],es,U if old else U+((exit,arrival),))
    yield from visit([(0,base)],[set(edges)-{(0,1)}],())

def localedge(i,a,b):
    return i,(min(a,b),max(a,b))

def pieces(m,U):
    # Union by explicit relabelling, and count the ends at unpaired faces.
    blocks={t:{t} for t in product(range(m),edges)}
    exposed=set()
    for (i,f) in free(m,U):
        exposed.update((i,e) for e in edges if f not in e)
    for (i,p),(j,q) in U:
        for a,b in [(0,1),(0,2),(1,2)]:
            A=blocks[localedge(i,p[a],p[b])]
            B=blocks[localedge(j,q[a],q[b])]
            if A is B:continue
            A.update(B)
            for elem in B:blocks[elem]=A
    for k,S in blocks.items():
        if k==min(S):yield S,S.isdisjoint(exposed)

def assignments(n,T,details):
    require(details,'marks required')
    P=list(pieces(n,T))
    S,closed=P.pop(0)
    require(closed and len(S)==5,'central edge')
    choices=[]
    for group,c in P:
        choices.append([set()]*(len(group)==6 if c else len(group)<=6)+
                       [group]*(len(group)==7 if c else len(group)<=7))
    for groups in product(*choices):
        L=set().union(*groups)
        if len(L)>7:continue
        def paircounts(i,j):
            x=(i,(0,j))
            y=(i,tuple(a for a in (1,2,3) if a!=j))
            return tuple(int(x in C)+int(y in C) for C in [S,L])
        yield [[paircounts(i,j) for j in (1,2,3)] for i in range(n)],L

def maps(a,b):
    i,f=a
    j,g=b
    p=tuple(x for x in V if x!=f)+(f,)
    for t in permutations(x for x in V if x!=g):
        q=t+(g,)
        if even(q)!=even(p):yield ((i,p),(j,q))

def boundary(n,T,long):
    # Enumerate partial matchings, allowing any unmatched facets to exit.
    def visit(todo,U):
        if not todo:
            ends=0
            for S,c in pieces(n,U):
                if (0,(0,1)) in S:continue
                mark=bool(S&long)
                lim=6+mark
                if c:
                    if len(S)!=lim:return
                else:
                    if len(S)>=lim:return
                    ends+=mark
            # Every marked path needs a following occurrence outside.
            if ends+len(long)<=7:yield U
        else:
            x=todo[0]
            yield from visit(todo[1:],U)
            for t,y in enumerate(todo[1:],1):
                for J in maps(x,y):
                    (i,p),(j,q)=J
                    if all((localedge(i,p[a],p[b]) in long)==(localedge(j,q[a],q[b]) in long)
                           for a,b in combinations(range(3),2)):
                        yield from visit(todo[1:t]+todo[t+1:],U+(J,))
    yield from visit(sorted(free(n,T)),T)

def attach(n,m,U,S):
    F=free(m,U)
    i,f=x=min((h,g) for h,e in S for g in V if g not in e and (h,g) in F)
    # A fresh neighbour can be labelled by any fixed odd map.
    p=tuple(g for g in V if g!=f)+(f,)
    q=tuple((0,1,3,2)[v] for v in p)
    yield m+1,U+(((i,p),(m,q)),)
    for y in F-{x}:
        if max(i,y[0])>=n:
            for J in maps(x,y):yield m,U+(J,)

def complete(n,T,long):
    require(len(long)>=2,'seed')
    stack=[(n,T)]
    while stack:
        m,U=stack.pop()
        marked=set()
        paths=[]
        for S,c in pieces(m,U):
            if (0,(0,1)) in S:continue
            if S.isdisjoint(long):
                if len(S)>6 or (c and len(S)!=6):break
            else:
                marked.update(S)
                if c and len(S)!=7:break
                if not c:paths.append(S)
        else:
            if len(marked)>7 or {(i,e) for i,e in marked if i<n}!=long:continue
            if paths:stack.extend(attach(n,m,U,paths[0]))
            else:
                require(len(marked)==7,'closure')
                yield m,U,marked
