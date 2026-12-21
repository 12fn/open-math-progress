"""Construct octagons geometrically, then forget vertices after their last use."""
from pathlib import Path
from collections import defaultdict
import sys

def graph(m,n):
    adj = defaultdict(set)
    for i in range(m):
        for j in range(n):
            face = [(4*i+r,4*j+c) for r,c in
                    [(0,1),(0,3),(1,4),(3,4),(4,3),(4,1),(3,0),(1,0)]]
            for u,v in zip(face,face[1:]+face[:1]):
                adj[u].add(v)
                adj[v].add(u)
    return adj

def count(m,n):
    adj = graph(m,n)
    vs = sorted(adj)
    if len(vs) != 4*m*n + 2*m + 2*n:
        raise ValueError("vertex count")
    bit = {v:1<<i for i,v in enumerate(vs)}
    # Track occupied earlier vertices which still touch the unprocessed region.
    states = {0:1}
    live = 0
    for v in vs:
        neighbors = sum(bit[u] for u in adj[v])
        live |= bit[v]
        for u in adj[v]:
            if max(adj[u]) == v:
                live &= ~bit[u]
        if max(adj[v]) < v:
            live &= ~bit[v]
        new = defaultdict(int)
        for s,t in states.items():
            new[s & live] += t
            if not s & neighbors:
                new[(s | bit[v]) & live] += t
        states = new
    if live or len(states)!=1:
        raise ValueError("open frontier")
    return states[0]

def read(file,sizes):
    rows = [list(map(int,line.split())) for line in Path(file).read_text().splitlines()]
    if list(map(len,rows)) != sizes:
        raise ValueError("table shape")
    return {(m,n):v for n,row in enumerate(rows,1) for m,v in enumerate(row,1)}

def residue(m,n):
    if m%2 and n%2:
        return 7
    if not m%2 and not n%2:
        return 1
    return 3

def valuation(x):
    if not x:
        raise ValueError("zero difference")
    return (x & -x).bit_length()-1

def check(root):
    old = read('printed.txt',[9,9,9,8,6,5,4,4,3])
    a = read(root/'free.txt',[9]*9)
    for (m,n),v in a.items():
        if count(m,n)!=v:
            raise ValueError(f'wrong f({m},{n})')
    if any(a[n,m]!=v for (m,n),v in a.items()):
        raise ValueError("rotation")
    changes = {k:v for k,v in old.items() if v!=a[k]}
    square = [[a[m,n]%16 for n in range(1,5)] for m in range(1,5)]
    if square != [[15,11,7,3],[11,1,3,9],[7,3,15,11],[3,9,11,1]]:
        raise ValueError("base square")
    if any(v%8!=residue(*k) for k,v in a.items()):
        raise ValueError("mod 8")
    if changes!={k:v for k,v in old.items() if v%8!=residue(*k)}:
        raise ValueError("printed residues")
    for (m,n),v in a.items():
        for k in range(1,n):
            d = n-k
            if valuation(v-a[m,k]) != (valuation(d)+2 if d%2==0 else 1+m%2):
                raise ValueError("2-adic difference")
    for k,v in sorted(changes.items()):
        print(f'f{k}  {v} -> {a[k]}')
    print(f'OK {len(a)} counts. Of {len(old)} printed entries, {len(changes)} differences.')
    if len(changes)!=18:
        raise ValueError("discrepancy count")

if __name__=='__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path('cert'))
