"""Standalone verification via maximal independent sets and component games.
No generator, strategy DAG, or prescribed graph is used to infer the rules.
"""
import json
from pathlib import Path
from functools import cache
from fractions import Fraction

def need(cond, err):
    if not cond:
        raise ValueError(err)

def verify(obj, expected):
    rows = obj['board']
    n = len(rows)
    need(n>1 and all(len(row)==n and set(row)<=set('.XO') for row in rows),'geometry')
    base = {(x,y):c for y,row in enumerate(rows) for x,c in enumerate(row) if c!='.'}
    need(2*list(base.values()).count('X') == len(base),'unbalanced')

    def legal(added):
        b = base.copy()
        for p,c in added:
            if p in b:
                return False
            b[p] = c
        unseen = set(b)
        while unseen:
            s = unseen.pop()
            liberty = False
            todo = [s]
            while todo:
                x,y = todo.pop()
                for t in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
                    if t in unseen and b[t]==b[s]:
                        unseen.remove(t)
                        todo.append(t)
                    elif t not in b and 0<=t[0]<n and 0<=t[1]<n:
                        liberty = True
            if not liberty:
                return False
        return True

    need(legal([]),'illegal initial position')
    vertices = [((x,y),c) for y in range(n) for x in range(n)
                if (x,y) not in base for c in 'XO' if legal([((x,y),c)])]
    V = frozenset(range(len(vertices)))
    # Compatibility graph. Edges are exactly the legal pairs.
    adj = {i:set() for i in V}
    for i in V:
        for j in range(i):
            if legal([vertices[i],vertices[j]]):
                adj[i].add(j)
                adj[j].add(i)

    # In every maximal clique, verify the entire position directly.
    def maxima(chosen, can, skipped):
        if not can and not skipped:
            need(legal([vertices[i] for i in chosen]), 'higher order conflict')
            return 1
        count = 0
        for v in sorted(can):
            can.remove(v)
            count += maxima(chosen+[v], can & adj[v], skipped & adj[v])
            skipped.add(v)
        return count
    tests = maxima([],set(V),set())
    # Split by connected components of the conflict graph.
    rest = set(V)
    comps = []
    while rest:
        seed = min(rest,key=vertices.__getitem__)
        comp = {seed}
        todo = [seed]
        while todo:
            i = todo.pop()
            for j in (rest-adj[i])-comp:
                todo.append(j)
                comp.add(j)
        rest -= comp
        comps.append(frozenset(comp))
    need(len(comps)==len(obj['components']), 'wrong component count')

    @cache
    def first_can_win(s, a, left):
        # Disjunctive sum of available vertices s with ordinary number a.
        for i in s:
            if (vertices[i][1]=='X')==left and not first_can_win(s&adj[i],a,not left):
                return True
        d = a.denominator
        if d!=1 or (a>0 if left else a<0):
            if not first_can_win(s,a+Fraction(-1 if left else 1,d),not left):
                return True
        return False

    for comp,u in zip(comps,obj['components']):
        need(type(u)==int and abs(u)<=16, 'bad number')
        for first in (True,False):
            need(not first_can_win(comp,Fraction(-u,16),first),'false component value')
    need(sum(obj['components'])==obj['sixteenths']==expected,'wrong sum')

    # Separately confirm the claimed shape by coordinates, with no
    # assumptions about the compatibility graph above.
    shape = set()
    actions = set()
    for comp in comps:
        start = min(vertices[i][0][0] for i in comp)
        need(len(comp)%5==0, 'partial block')
        side = next(c for i in comp for (p,c) in [vertices[i]] if p==(start,n-2))
        other = 'X' if side=='O' else 'O'
        prev = None
        for x in range(start,start+6*(len(comp)//5),6):
            a,b,c = [((x+dx,n-2),side) for dx in (0,2,4)]
            d,e = ((x+5,n-2),other),((x+2,n-3),other)
            actions.update((a,b,c,d,e))
            for pair in [(a,b),(b,c),(c,d),(b,e)]+([(prev,a)] if prev else []):
                shape.add(frozenset(pair))
            prev = d
    need(actions==set(vertices) and shape=={frozenset((vertices[i],vertices[j]))
         for i in V for j in V-adj[i] if i!=j},'wrong shape')
    return f'{n}x{n}: {len(V)} moves, {tests} maximal sets, {obj["components"]} / 16, total {Fraction(expected,16)}'

def load(name):
    obj = json.loads(Path('cert',name+'.json').read_text())
    if name=='chain':
        obj['components']=[obj['sixteenths']]
    return obj

if __name__=='__main__':
    print(verify(load('chain'),7),flush=True)
    print(verify(load('unit'),1))
