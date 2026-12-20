#!/usr/bin/env python3
"""Check an orbit cover by boundary closure and the domination certificates."""
from check_witness import ROOT, require, graph, DIR, PAPER, FORK, points, cheaper
from itertools import product
from collections import Counter
from pathlib import Path
import json
import sys

def shift(p):
    a,b = min(p)
    return frozenset((x-a,y-b) for x,y in p)

def copies(p):
    # Send the ordered basis to each pair of adjacent unit directions.
    for j,s in product(range(6),[-1,1]):
        a,b = DIR[j]
        c,d = DIR[(j+s)%6]
        yield shift([(a*x+c*y,b*x+d*y) for x,y in p])

def check(path):
    signatures = {}
    counts = Counter()
    representatives = []
    gaps = set()
    for j,(raw,a,b) in enumerate(json.loads(path.read_text())):
        cs = points(raw)
        n = len(cs)
        require(1<=n<=8 and len(set(cs))==n,'bad number of cells')
        adj,edges = graph(cs)
        reached = {0}
        for _ in range(n):
            for u,v in edges:
                if u in reached or v in reached:
                    reached.update([u,v])
        require(len(reached)==n and len(edges)==n-1,'dual is not a tree')
        for q in copies(cs):
            require(signatures.setdefault(q,j)==j,'repeated orbit')
        representatives.append(set(cs))
        counts[n]+=1
        # Sorted lattice corners are the vertex labels, starting at zero.
        for sol in (a,b):
            D = set(sol)
            require(len(D)==len(sol) and all(type(v)==int and 0<=v<len(adj) for v in sol),
                    'bad dominating set labels')
            require(all(v in D or D&adj[v] for v in range(len(adj))), 'not dominating')
        require(all(not adj[v]&set(b) for v in b),'independence violated')
        require(not cheaper(adj,len(a),False),'ordinary set not optimal')
        require(len(a)<=len(b),'reversed optima')
        if len(a)<len(b):
            require(not cheaper(adj,len(b),True),'independent set not optimal')
            require((len(a),len(b))==(10,11),'unexpected optima')
            gaps.add(j)

    require(frozenset([(0,0)]) in signatures, 'missing root')
    for p in representatives:
        if len(p)==8:
            continue
        # Test all sites of the expanded bounding box, including both extremes.
        for x in range(min(u for u,v in p)-1,max(u for u,v in p)+2):
            for y in range(min(v for u,v in p)-1,max(v for u,v in p)+2):
                if (x,y) in p:
                    continue
                if sum((x-u)**2+(x-u)*(y-v)+(y-v)**2==1 for u,v in p)==1:
                    require(shift(p|{(x,y)}) in signatures,'missing leaf extension')
    expected = {signatures[shift(p)] for p in [*PAPER.values(),FORK]}
    require(len(expected)==4 and gaps==expected,'unexpected strict gaps')
    require([counts[k] for k in range(1,9)]==[1,1,2,5,12,36,118,411],'orbit counts')
    print('Verified orbit cover for n=1..8:',*[counts[k] for k in range(1,9)])
    print('Strict gaps exactly H1, H2, B(8), fork. All have gamma=10, i=11.')

if __name__=='__main__':
    try:
        check(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'small.json')
    except (KeyError,TypeError,IndexError,ValueError) as err:
        sys.exit(f'REJECT: {err}')
