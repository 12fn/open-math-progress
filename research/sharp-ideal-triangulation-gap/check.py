"""Replay the finite proof of the sharp gap from tree.txt.
Run from this folder: python3 -B check.py"""
import json
from itertools import combinations, permutations, product
from collections import Counter
from bounds import U, R, DEN, TARGET, charge, cost, outside, times, require

import witness
import topology as top
import local

V = range(4)
EDGES = list(combinations(V,2))
PERMS = list(permutations(V))
ODD = [p for p in PERMS if not local.even(p)]
require(len(ODD)==12,'parity')
# G[4*t+f] is None or (neighbour, vertex map). Edge numbers 6*t+e.
FAC = [[4*t+f for f in V if f not in ab]
       for t in range(64) for ab in EDGES]
def image(p,e):
    a,b = EDGES[e]
    return EDGES.index(tuple(sorted((p[a],p[b]))))
PAIRS = {(p,f): [(e,image(p,e)) for e,ab in enumerate(EDGES) if f not in ab]
         for p in ODD for f in V}

def parts(G):
    n = len(G)//4
    require(n<=64,'size guard')
    parent = list(range(6*n))
    def root(x):
        while x!=parent[x]:
            x = parent[x]
        return x
    for i,z in enumerate(G):
        if z is None: continue
        u,p = z
        if i>4*u+p[i%4]: continue
        for e,d in PAIRS[p,i%4]:
            parent[root(6*u+d)] = root(6*(i//4)+e)
    groups = {}
    for i in range(6*n):
        groups.setdefault(root(i),[]).append(i)
    ans = []
    for a in groups.values():
        ends = [f for i in a for f in FAC[i] if G[f] is None]
        require(len(ends) in (0,2),'edge ends')
        ans.append((a,ends))
    return ans

def join(G,f,u,p):
    g = 4*u+p[f%4]
    H = G.copy()
    if 4*u==len(G): H.extend([None]*4)
    require(f!=g and H[f] is H[g] is None,'face reuse')
    H[f],H[g] = (u,p),(f//4,tuple(p.index(i) for i in V))
    return H

def attach(G,f,forced=None):
    # forced, if given, is the entire (one-element) list of possible mates.
    if forced is None:
        yield join(G,f,len(G)//4,ODD[0])
    for g in (range(len(G)) if forced is None else [forced]):
        if f!=g and G[g] is None:
            for p in ODD:
                if p[f%4]==g%4:
                    yield join(G,f,g//4,p)

def normal(G,five):
    # Reconstructible adjacency table with labels propagated from one sector.
    def encode(t,q):
        order = [t]
        lab = {t:(0,q)}
        code = []
        for i in order:
            _,x = lab[i]
            for f in x:
                z = G[4*i+f]
                if z is None:
                    code.append((-1,))
                    continue
                h,p = z
                y = tuple(p[b] for b in x)
                if h not in lab:
                    lab[h] = len(order),y
                    order.append(h)
                k,r = lab[h]
                code.append((k,tuple(r.index(b) for b in y)))
        require(4*len(order)==len(G),'disconnected')
        return tuple(code)
    return min(encode(e//6,q) for e in five for q in PERMS
               if tuple(sorted(q[:2]))==EDGES[e%6])

def example_code():
    T = top.decode('kLvALAQkcffegijihjjqlpqcctgwlm')
    F = set()
    for t in range(top.count(T)):
        for e,ab in enumerate(EDGES):
            if len(top.orbit(T,t,ab))==5: F.add(6*t+e)
    return normal([T[i] for i in sorted(T)],F)

def lower(n,C,y):
    require(len(y)==len(C) and all(type(x)==int for x in y),'weights')
    require(len(C[0])==5 and len(C[1])<=7 and all(len(a)==6 for a in C[2:]),'columns')
    w = [[0,0,0] for _ in range(n)]
    for a,b in zip(C,y):
        for e in a:
            i,j = EDGES[e%6]
            w[e//6][(i^j)-1] += b
    v = times(y[0]-y[1],R)[0]//DEN - sum(map(cost,w))
    if len(C[1])<7:
        v -= (7-len(C[1]))*outside(y[1])
    return v

def strip(paths):
    ones = [b for a,b in paths if len(a)==1]
    if len(ones)!=1: return False
    f,g = ones[0]
    return f!=g and sorted(len(a) for a,b in paths if sorted(b)==sorted([f,g]))==[1,3,5]

class Proof:
    def __init__(self,stream):
        self.stream = stream
        self.stats = Counter()
        self.stars = set()
        self.done = set()
        self.example = example_code()
        self.weak = U

    def read(self,n,C,paths):
        return json.loads(next(self.stream))

    def ask(self,n,C,paths=None):
        r = self.read(n,C,paths)
        if type(r)==int:
            require(r==-1 if paths is None else any(r in b for a,b in paths),'branch')
            return r
        v = lower(n,C,r)
        require(v>TARGET,('bad bound',n,C,r,v))
        self.weak = min(v,self.weak)
        return None

    def start(self):
        for n,U0 in local.stars():
            self.stats['raw'] += 1
            G = [None]*(4*n)
            for (i,x),(j,z) in U0:
                p = tuple(z[x.index(v)] for v in V)
                require(p in ODD,'orientation')
                G = join(G,4*i+x[3],j,p)
            (A,b),*other = parts(G)
            require(0 in A and len(A)==5 and not b,'central')
            key = normal(G,A)
            if key in self.stars: continue
            self.stars.add(key)
            self.stats['stars'] += 1
            choices = [[d for d in (6,7) if (len(a)<=d if b else len(a)==d)]
                       for a,b in other]
            for degrees in product(*choices):
                L = [i for (a,b),d in zip(other,degrees) if d==7 for i in a]
                if len(L)>7: continue
                self.stats['mark'] += 1
                C = [A,L]+[a for (a,b),d in zip(other,degrees) if d==6 and not b]
                if self.ask(n,C) is None:
                    self.stats['early'] += 1
                elif L:
                    self.seven(G,6*n,set(L))
                else:
                    # All open pieces here have prescribed degree six.
                    self.stats['empty'] += 1
                    ends = [b for a,b in other if b and len(a)==6]
                    require(any(f==g for f,g in ends),'unmarked case')

    def seven(self,G,m,L):
        self.stats['seven visits'] += 1
        (A,_),*other = parts(G)
        marked = set()
        todo = []
        for a,b in other:
            if L.intersection(a):
                if any(e<m and e not in L for e in a): return
                marked.update(a)
                if b: todo.append((a,b))
                elif len(a)!=7: return
            elif len(a)>6 or (not b and len(a)!=6): return
        if len(marked)>7: return
        if todo:
            a,b = max(todo,key=lambda x:len(x[0]))
            for H in attach(G,b[0]):
                self.seven(H,m,L)
        else:
            require(len(marked)==7,'missing 7-edge')
            key = normal(G,A)
            self.stats['seven closed'] += 1
            if key in self.done: return
            self.done.add(key)
            self.stats['roots'] += 1
            self.finish(G)

    def finish(self,G):
        s = self.stats
        s['visits'] += 1
        n = len(G)//4
        s['max'] = max(s['max'],n)
        (A,_),*other = parts(G)
        sevens = [a for a,b in other if not b and len(a)==7]
        require(sevens and len(A)==5,'lost exceptional edge')
        if len(sevens)>1: return
        seven, = sevens
        paths,C = [],[A,seven]
        for a,b in other:
            if a==seven: continue
            if len(a)>6 or (not b and len(a)!=6): return
            if b: paths.append((a,b))
            else: C.append(a)
        for a,b in paths:
            if len(a)==6:
                s['forced'] += 1
                for H in attach(G,*b):
                    self.finish(H)
                return
        if strip(paths):
            s['strip'] += 1
            return
        if not paths: s['full'] += 1
        if not paths and normal(G,A)==self.example:
            s['example'] += 1
            return
        f = self.ask(n,C,paths)
        if f is None:
            s['late'] += 1
        else:
            s['branches'] += 1
            for H in attach(G,f):
                self.finish(H)

EXPECTED = {'raw':141, 'stars':15, 'mark':2639, 'early':2590, 'empty':2,
            'seven visits':10523, 'seven closed':166, 'roots':99,
            'visits':97707, 'forced':11734, 'strip':2, 'branches':2055,
            'late':2135, 'full':6, 'example':2, 'max':21}

def verify(stream):
    proof = Proof(stream)
    proof.start()
    require(not stream.read(),'extra data')
    require(dict(proof.stats)==EXPECTED,('counts',proof.stats))
    require(proof.weak>8816776*U//10**8,'weakest support')
    return proof

if __name__=='__main__':
    print('witness gap',witness.check())
    print('shortfall charge',charge())
    with open('tree.txt') as stream:
        proof = verify(stream)
    print(proof.stats,'weakest',proof.weak)
    print('OK sharp gap')
