#!/usr/bin/env python3
"""Verify the finite counterexample, independent of the cell DP. Stdlib only."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
# Dual directions in axial coordinates. Hexagon vertices are in thirds.
DIR = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
VERT = [(2,-1),(1,1),(-1,2),(-2,1),(-1,-1),(1,-2)]
# From Fig. 30, reflected across the horizontal, and Fig. 26 shortened to S(3).
PAPER = {
 'hOne': [(0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(5,2)],
 'hTwo': [(0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(5,0),(6,0)],
 'bat': [(0,0),(1,0),(2,0),(3,0),(-1,1),(0,-1),(3,1),(4,-1)]}

FORK = [(0,0),(1,0),(1,1),(2,1),(3,1),(4,1),(4,2),(5,0)]

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def points(raw):
    require(all(len(p)==2 and all(type(x)==int for x in p) for p in raw),'nonintegral point')
    return [tuple(p) for p in raw]

def word(cs):
    ds = [DIR.index((x-u,y-v)) for (u,v),(x,y) in zip(cs, cs[1:])]
    return ''.join({0:'S',1:'A',5:'R'}[(v-u)%6] for u,v in zip(ds,ds[1:]))

def graph(cs, labels=None):
    polygons = [[(3*x+u,3*y+v) for u,v in VERT] for x,y in cs]
    allpts = set().union(*polygons)
    if labels is None:
        labels = sorted(allpts)
    require(len(allpts)==len(labels)==4*len(cs)+2 and allpts==set(labels), 'wrong corners')
    idx = {p:i for i,p in enumerate(labels)}
    faces = [[idx[p] for p in h] for h in polygons]
    adj = [set() for _ in labels]
    links = set()
    for j,h in enumerate(faces):
        for u,v in zip(h,h[1:]+h[:1]):
            adj[u].add(v)
            adj[v].add(u)
        for k in range(j):
            meet = set(h).intersection(faces[k])
            if meet:
                require(len(meet)==2 and abs(h.index(min(meet))-h.index(max(meet))) in [1,5],
                        'contact other than a side')
                links.add((k,j))
    require(all(len(row) in (2,3) for row in adj),'bad degree')
    require(sum(map(len,adj))==2*(5*len(cs)+1),'edge count')
    return adj,links

def prune(adj):
    sets = [{u for u,ns in enumerate(adj) if len(ns)==3}]
    for _ in range(2):
        sets.append({u for u in sets[-1] if len(adj[u]&sets[-1])>=2})
    return sets

def connected_without(adj,v):
    seen = {v}
    todo = [(v+1)%len(adj)]
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(adj[u]-seen)
    return len(seen)==len(adj)

def cheaper(adj, bound, independent):
    """Test existence with < bound selections by branching on an uncovered vertex.
    remaining contains all allowed selections. At each node a greedy family
    of disjoint candidate sets bounds the additional number of choices below.
    """
    n = len(adj)
    full = (1<<n)-1
    balls = [sum(1<<v for v in ns|{u}) for u,ns in enumerate(adj)]
    def dfs(uncovered,remaining,slots):
        if not uncovered:
            return True
        if slots<=0:
            return False
        demands = []
        while_bits = uncovered
        while while_bits:
            b = while_bits & -while_bits
            while_bits ^= b
            c = remaining & balls[b.bit_length()-1]
            if not c:
                return False
            demands.append(c)
        demands.sort(key=int.bit_count)
        used = count = 0
        for c in demands:
            if not used & c:
                used |= c
                count += 1
                if count>slots:
                    return False
        choices = demands[0]
        while choices:
            b = choices & -choices
            choices ^= b
            remaining ^= b  # exclude previous alternatives in later branches
            cover = balls[b.bit_length()-1]
            if dfs(uncovered & ~cover, remaining & ~cover if independent else remaining, slots-1):
                return True
        return False
    return dfs(full,full,bound-1)

def check_lean_data(graphs):
    # The exact adjacency data imported by Lean, one list of rows per graph.
    lines = (ROOT/'lean'/'Graphs.lean').read_text().splitlines()
    for name,adj in graphs.items():
        start = lines.index(f'def {name} : Graph {len(adj)} := rows {len(adj)}')
        raw = json.loads(lines[start+1].strip())
        require(raw==[sorted(ns) for ns in adj], 'Lean data mismatch: '+name)

def check_printed(eight,g):
    # Compare the printed face labels cycle by cycle, not just as a graph.
    proof = (ROOT/'proof.md').read_text()
    lines = proof.split('~~~text')[1].split('~~~')[0].strip().splitlines()
    require(len(lines)==len(FORK),'printed faces')
    labels = points(eight['corners'])
    for j,((x,y),line) in enumerate(zip(FORK,lines)):
        number,*face=map(int,line.split())
        require(number==j+1 and len(set(face))==len(face)==6,'cycle length')
        require({labels[v] for v in face}=={(3*x+a,3*y+b) for a,b in VERT},'cycle corners')
        require(all(v in g[u] for u,v in zip(face,face[1:]+face[:1])),'cycle order')
    for k,symbol in [('gamma','D'),('i','I')]:
        members=','.join(map(str,eight[k][1]))
        require(symbol+'='+r'\{'+members+r'\}' in proof,'printed upper bound')

def check(path,smallpath):
    data = json.loads(path.read_text())
    require(set(data)=={'code','centres','corners','gamma','i'},'certificate fields')
    cs = points(data['centres'])
    require(len(cs)==9 and word(cs)==data['code']=='ARSSASA','wrong chain code')
    g,links = graph(cs,points(data['corners']))
    require(links=={(j,j+1) for j in range(8)},'non-path')
    require(all(connected_without(g,v) for v in range(len(g))),'cut vertex')
    eight = json.loads(smallpath.read_text())
    require(set(eight)=={'centres','corners','gamma','i'},'eight fields')
    cells8 = points(eight['centres'])
    require(cells8==FORK,'wrong fork centres')
    e,links = graph(cells8,points(eight['corners']))
    require(links=={(j,j+1) for j in range(6)}|{(5,7)},'wrong fork geometry')
    require(all(connected_without(e,v) for v in range(len(e))),'cut vertex in fork')
    smallcore = prune(e)
    require(list(map(len,smallcore))==[14,10,8],'fork pruning')
    print('Fork: 34 vertices, 41 edges. Host pruning:', *map(sorted,smallcore))
    graphs = {'exampleG':g,'fork':e}
    core = prune(g)
    require(list(map(len,core))==[16,8,2],'host pruning')
    print('ARSSASA: 38 vertices, 46 edges. Host pruning:', *map(sorted,core))
    for name,cs in PAPER.items():
        h,links = graph(cs)
        if name=='bat':
            require(links=={(0,1),(1,2),(2,3),(0,4),(0,5),(3,6),(3,7)},'bat geometry')
        else:
            require(links=={(j,j+1) for j in range(7)},'Figure 30 geometry')
            require(word(cs)=={'hOne':'ARSSAR','hTwo':'ARSSRA'}[name],'Figure 30 code')
        graphs[name]=h
        stages = list(map(len,prune(h)))
        require(stages==([14,12,12] if name=='bat' else [14,8,4]),'forbidden pruning')
        require(stages[-1]>len(core[-1]),'pruning does not exclude '+name)
        require(len(h)==len(e) and stages[-1]!=len(smallcore[-1]),'possible fork isomorphism')
        print(name, 'pruning:', stages)
    check_lean_data(graphs)
    verify(e,eight,10)
    verify(g,data,11)
    check_printed(eight,e)

def verify(g,data,goal):
    for name in ('gamma','i'):
        k,chosen = data[name]
        require(type(k)==int and all(type(x)==int and 0<=x<len(g) for x in chosen),'bad labels')
        D = set(chosen)
        require(k==len(D)==len(chosen),'bad size for '+name)
        require(all(v in D or adj&D for v,adj in enumerate(g)),'undominated vertex for '+name)
        if name=='i':
            require(all(not g[v]&D for v in D),'not independent')
        require(not cheaper(g,k,name=='i'),'smaller solution for '+name)
        require(k==goal+(name=='i'),'wrong target')
        print(name, '=', k, 'by witnesses and independent branching')
    print('Witness verified.')

if __name__=='__main__':
    try:
        check(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'witness.json',
              Path(sys.argv[2]) if len(sys.argv)>2 else ROOT/'eight.json')
    except (KeyError,TypeError,IndexError,ValueError) as err:
        sys.exit(f'REJECT: {err}')
