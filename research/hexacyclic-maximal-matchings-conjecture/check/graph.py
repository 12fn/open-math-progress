#!/usr/bin/env python3
"""Verify the witnesses directly. No matrix calculations or search imports."""
import json
from collections import Counter
from pathlib import Path
import sys

def require(ok, why):
    if not ok:
        raise ValueError(why)

def distances(graph,source):
    d = {source:0}
    q = [source]
    for v in q:
        for u in graph[v]:
            if u not in d:
                q.append(u)
                d[u] = d[v]+1
    return d

def verify(d,word):
    require(d['word']==word,'wrong word')
    edges = [tuple(e) for e in d['edges']]
    require(len(edges)==25 and edges==sorted(set(edges)), 'edge multiplicity or order')
    require(all(type(u)==type(v)==int and 0<=u<v<20 for u,v in edges),'bad endpoints')
    nb = [set() for _ in range(20)]
    for u,v in edges:
        nb[u].add(v)
        nb[v].add(u)
    cells = []
    for i,c in enumerate(word):
        j = (i+1)%5
        x,y = 10+2*i,11+2*i
        cycle = ([i,j,j+5,y,x,i+5] if c=='B' else [i,x,y,j,j+5,i+5])
        face = {tuple(sorted(e)) for e in zip(cycle,cycle[1:]+cycle[:1])}
        require(len(set(cycle))==len(face)==6 and face<=set(edges),'bad cell')
        cells.append(face)
        dt,db = distances(nb,i)[j],distances(nb,i+5)[j+5]
        require((dt,db)==((1,3) if c=='B' else (3,1)), 'type by distance')
    require(set.union(*cells)==set(edges),'extra edge')
    for i in range(5):
        require(cells[i-1]&cells[i]=={(i,i+5)}, 'wrong rung')
        require(not (cells[i]&cells[(i+2)%5]), 'shared nonconsecutive edge')
    require(all(sum(any(v in e for e in f) for f in cells)<=2 for v in range(20)),
            'vertex on three cells')

    # Enumerate every matching exactly once in increasing edge index order.
    # At every node try adding ANY disjoint edge to test maximality.
    endpoints = [set(e) for e in edges]
    found = set()
    def extend(start,covered,mask):
        maximal = True
        for i,e in enumerate(endpoints):
            if covered.isdisjoint(e):
                maximal = False
                if i>=start:
                    extend(i+1,covered|e,mask|(1<<i))
        if maximal:
            found.add(mask)
    extend(0,set(),0)
    require(d['masks']==sorted(found),'incomplete or invalid set of maximal matchings')
    hist = Counter(m.bit_count() for m in found)
    require(d['histogram']==[hist[i] for i in range(11)],'wrong size distribution')
    require(d['total']==len(found),'wrong total')
    print(word, d['histogram'], d['total'])
    return len(found)

def main(root):
    data = [json.loads((root/(w+'.json')).read_text()) for w in ('BBBCC','BBBBB')]
    a,b = (verify(d,w) for d,w in zip(data,('BBBCC','BBBBB')))
    delta = [x-y for x,y in zip(data[0]['histogram'],data[1]['histogram'])]
    require(delta==[0]*7+[9,-30,8,0],'polynomial difference')
    require(a<b,'no strict counterexample')

if __name__=='__main__':
    main(Path(sys.argv[1] if len(sys.argv)>1 else 'certificates'))
