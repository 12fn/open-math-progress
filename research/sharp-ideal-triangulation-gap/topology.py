"""Exact marked-exterior replay. No topology libraries. Facets are
(tetrahedron, missing vertex). Permutations include the missing vertex."""
from itertools import permutations
from string import ascii_letters, digits

V = range(4)
ID = tuple(V)
SWAP = (0,1,3,2)

def require(ok, why):
    if not ok:
        raise ValueError(why)

def perm(s):
    p = tuple(map(int,s))
    require(sorted(p)==list(V),'bad permutation')
    return p

def pair(T,i,f,j,p):
    g = p[f]
    require((i,f)!=(j,g) and (i,f) not in T and (j,g) not in T,'double pairing')
    T[i,f] = j,p
    T[j,g] = i,tuple(p.index(v) for v in V)

def count(T):
    n = len(T)//4
    require(set(T)=={(i,f) for i in range(n) for f in V},'missing facet')
    return n

def rename(T,m):
    n = count(T)
    require(sorted(i for i,_ in m)==list(range(n)),'bad relabelling')
    m = [(i,perm(p)) for i,p in m]
    U = {}
    for (i,f),(j,p) in T.items():
        a,x = m[i]
        b,y = m[j]
        if (a,x[f]) not in U:
            pair(U,a,x[f],b,tuple(y[p[x.index(v)]] for v in V))
    return U

def diagram(pd):
    # Four-term subdivision. Each sector runs from j to j+1.
    T = {}
    sides = {}
    for c,row in enumerate(pd):
        for j,arc in enumerate(row):
            i = 4*c+j
            prev = 4*c+(j-1)%4
            pair(T,i,1-j%2,prev,SWAP)
            sides.setdefault(arc,[]).append((i,prev))
    for (i,p),(j,q) in sides.values():
        pair(T,i,3,q,SWAP)
        pair(T,j,3,p,SWAP)
    return T

def orbit(T,t,S):
    # local occurrences of a simplex
    todo = [(t,tuple(sorted(S)))]
    seen = set()
    while todo:
        i,s = todo.pop()
        if (i,s) in seen:
            continue
        seen.add((i,s))
        for f in V:
            if f not in s:
                j,p = T[i,f]
                todo.append((j,tuple(sorted(p[x] for x in s))))
    return seen

def cycle(T,star):
    d = len(star)
    require(d>=2 and len(set(i for i,p in star))==d,'star repeats tetrahedron')
    for k,(i,p) in enumerate(star):
        j,q = star[(k+1)%d]
        h,g = T[i,p[2]]
        require(h==j and tuple(g[v] for v in p)==(q[0],q[1],q[3],q[2]),'bad star')

def collapse(T,star,poles):
    # Identify which endpoint is an internal pole, using the original
    # vertex marking transported through the two collapses.
    i,p = star[0]
    tips = [orbit(T,i,[p[b]]) for b in (0,1)]
    require(tips[0].isdisjoint(tips[1]),'loop')
    b, = [j for j in (0,1) if tips[j] in poles]
    require(tips[1-b] not in poles,'wrong target')
    P = tips[b]
    require(len(set(t for t,s in P))==len(P),'pole twice')
    link = {min(orbit(T,t,[q[b],q[2]])) for t,q in star}
    require(len(link)==len(star) and len(link)>=3,'link is not a simple cycle')
    poles.remove(P)
    return {(t,q[a]):(t,tuple(q[1-a] if v==q[a] else q[a] if v==q[1-a] else v
                              for v in V)) for t,q in star for a in (0,1)}

def pillow(T,star):
    require(len(star)==2,'pillow size')
    # One opposite edge must have a distinct-tetrahedron star
    # disjoint from the OTHER pillow tetrahedron.
    for (i,p),(j,q) in (star,star[::-1]):
        A = orbit(T,i,p[2:])
        if len(A)>=3 and len({t for t,s in A})==len(A) and all(t!=j for t,s in A):
            break
    else:
        raise ValueError('no ball for pillow')
    return {(i,p[a]):(j,tuple(q[SWAP[p.index(v)]] for v in V))
            for (i,p),(j,q) in (star,star[::-1]) for a in (0,1)}

def exchange(U,star,new,offset,kind):
    d = len(star)
    sets = list(map(frozenset,new))
    if kind=='B':
        pass
    elif kind=='3':
        require(d==3 and sorted(map(sorted,sets))==[[0,2,3,4],[1,2,3,4]],'bad 3-2')
    else:
        require(kind=='F' and d==4 and len(new)==4,'bad octahedron')
        axis = set.intersection(*map(set,sets))
        require(axis in ({2,4},{3,5}),'bad diagonal')
        expected = [axis|{a,b} for a in (0,1) for b in set(range(2,6))-axis]
        require(sorted(map(sorted,expected))==sorted(map(sorted,sets)),'bad 4-4')
    # Glue equal interior facets. Map each old exterior facet to the
    # corresponding new one by formal vertex labels.
    slots = {}
    for k,w in enumerate(new):
        for f in V:
            slots.setdefault(frozenset(w)-{w[f]},[]).append((offset+k,f,w))
    def match(w,f,y,g):
        return tuple(g if v==f else y.index(w[v]) for v in V)
    ports = {}
    for k,(i,p) in enumerate(star):
        w = tuple((0,1,2+k,2+(k+1)%d)[p.index(v)] for v in V)
        if kind=='B':
            w = tuple((0,1,2,3+k)[p.index(v)] for v in V)
        for f in p[:3 if kind=='B' else 2]:
            (j,g,y), = slots.pop(frozenset(w)-{w[f]})
            ports[i,f] = (j,match(w,f,y,g))
    for (i,f,w),(j,g,y) in slots.values():
        pair(U,i,f,j,match(w,f,y,g))
    return ports

def move(T,record,poles):
    kind,old,words = record
    star = [(i,perm(p)) for i,p in old]
    if kind=='B':
        (i,p),(j,q)=star
        h,g=T[i,p[3]]
        require(i!=j and h==j and tuple(g[v] for v in p)==q and not words,'bad 2-3')
        words=['0134','1234','2034']
    else:
        cycle(T,star)
    dead = {i for i,p in star}
    live = [i for i in range(count(T)) if i not in dead]
    U = {}
    ports = {(i,f):(k,ID) for k,i in enumerate(live) for f in V}
    flat = {}
    if kind in ('C','2'):
        require(not words,'unexpected replacement')
        flat = collapse(T,star,poles) if kind=='C' else pillow(T,star)
    else:
        ports.update(exchange(U,star,[tuple(map(int,w)) for w in words],len(live),kind))
    # Trace each surviving facet across all flattened pairs.
    for (i,f),(a,x) in ports.items():
        if (a,x[f]) in U:
            continue
        j,p = T[i,f]
        for _ in range(len(flat)+1):
            if (j,p[f]) in ports:
                break
            h,q = flat[j,p[f]]
            j,r = T[h,q[p[f]]]
            p = tuple(r[q[v]] for v in p)
        b,y = ports[j,p[f]]
        pair(U,a,x[f],b,tuple(y[p[x.index(v)]] for v in V))
    # Remaining pole is transported by any surviving occurrence.
    for k,P in enumerate(poles):
        j,s = next((live.index(i),s) for i,s in P if i in live)
        poles[k] = orbit(U,j,s)
    require(count(U)==len(live)+len(words),'size')
    return U

def decode(sig):
    # First-generation Regina signatures for small closed face pairings.
    codes = [ (ascii_letters+digits+'+-').index(c) for c in sig ]
    n = codes[0]
    L = (2*n+2)//3
    acts = [(c>>b)&3 for c in codes[1:L+1] for b in (0,2,4)]
    require(len(codes)==1+L+2*(n+1) and not any(acts[2*n:]),'signature length')
    lex = list(permutations(V))
    T = {}
    a = 0
    fresh = 1
    h = L+1
    for i in range(n):
        for f in V:
            if (i,f) in T:
                continue
            if acts[a]==1:
                pair(T,i,f,fresh,ID)
                fresh += 1
            else:
                require(acts[a]==2 and codes[h]<fresh,'signature action')
                pair(T,i,f,codes[h],lex[codes[h+n+1]])
                h += 1
            a += 1
    require(fresh==count(T)==n,'signature count')
    return T

def replay(c):
    T = rename(diagram(c['pd']),c['start'])
    t,p = c['start'][0]
    poles = [orbit(T,t,[v]) for v in perm(p)[:2]]
    for k,record in enumerate(c['moves']):
        require(not poles or record[0] in ('C','2'),'collapse order')
        T = move(T,record,poles)
    require(not poles and len(orbit(T,0,[0]))==4*count(T),'expected one ideal vertex')
    require(rename(T,c['iso'])==decode(c['signature']),'signature mismatch')
    return T
