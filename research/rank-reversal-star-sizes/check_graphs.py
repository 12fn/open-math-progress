"""Exact check of the example graphs of convexity.md, section 1. Standard library only.

A row of certificates/graphs.json is i, n and the numbers c_1, c_2, ... such that after the
new arc the score of y minus the score of w equals the sum of c_j*a_j. Here i is the distance
at which the second difference is tested and n is the number of leaves on each side.
The program builds each graph, one-way and two-way, and finds all distances by search.
"""
from collections import deque
from pathlib import Path
import json

def require(ok):
    if not ok:
        raise ValueError('invalid graph certificate')

def graph(i,n,back):
    # y=0, w=1. Even numbers are on the side of y, odd numbers are their mirror images.
    # The new arc goes from 4 to 0.
    edges=[(0,1),(1,0)]
    for side in (0,1):
        parent=side
        for level in range(1,max(i,2)+1):
            child=2*level+side
            edges.append((child,parent))
            parent=child
        for j in range(n):
            edges.append((2*(i+1+j)+side,parent))
    if back:
        edges+= [(v,u) for u,v in edges]
    return set(edges)

def distances(edges,end):
    ds={end:0}
    q=deque([end])
    while q:
        v=q.popleft()
        for u,w in edges:
            if w==v and u not in ds:
                ds[u]=ds[v]+1
                q.append(u)
    return ds

def gap(edges):
    nodes={v for e in edges for v in e}
    d0,d1=distances(edges,0),distances(edges,1)
    require(d0.keys()==d1.keys()==nodes)
    coeff=[0]*len(nodes)
    for v in nodes:
        coeff[d0[v]]+=1
        coeff[d1[v]]-=1
    require(coeff[0]==0)
    while coeff and coeff[-1]==0:
        coeff.pop()
    return coeff[1:]

def verify(rows):
    expected={(1,0)}|{(i,n) for i in range(2,13) for n in (1,5,24)}
    require(len(rows)==len(expected))
    for i,n,row in rows:
        require(all(type(v) is int for v in [i,n]+row))
        require((i,n) in expected)
        expected.remove((i,n))
        for back in (False,True):
            g=graph(i,n,back)
            require((4,0) not in g and gap(g)==[])
            require(gap(g|{(4,0)})==row)
        if i==1:
            require(sum(a*b for a,b in zip([3,2,0],row))==-1)
        if (i,n)==(2,5):
            require(sum(a*b for a,b in zip([10,7,5,2],row))==-4)

if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('certificates').joinpath('graphs.json').read_text()))
    print('Graphs for distances 1 to 12, one-way and two-way: ties before, stated gaps after (-1 for (3,2,0), -4 for (10,7,5,2)).')
