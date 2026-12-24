"""Checks the pairs found by construct.py, by breadth-first search in the tree. Uses nothing from construct.py."""
from collections import deque
import json
import sys


def distances(g,start):
    d = [-1]*len(g)
    d[start] = 0
    q = deque([start])
    while q:
        x = q.popleft()
        for y in g[x]:
            if d[y] < 0:
                d[y] = d[x]+1
                q.append(y)
    return d


def profiles(g,pair,rooted):
    A,B = pair
    n = len(g)
    assert len(A)==len(B) and len(set(A+B))==len(A+B)
    assert all(type(v) is int and 0<=v<n for v in A+B)
    if rooted:
        D = distances(g,0)
        assert sorted(D[v] for v in A) == sorted(D[v] for v in B)
    def profile(s):
        freq = [0]*n
        for i,x in enumerate(s):
            d = distances(g,x)
            for y in s[:i]:
                freq[d[y]] += 1
        assert not freq[0] and sum(freq)==len(s)*(len(s)-1)//2
        return freq
    f = profile(A)
    assert f == profile(B)
    return len(A),f


if __name__ == "__main__":
    print('tree n rooted halves best pairs_per_side six_groups')
    for line in sys.stdin:
        w = json.loads(line)
        p = w['parent']
        n = len(p)
        g = [[] for _ in p]
        assert p[0] == -1
        for i,j in enumerate(p[1:],1):
            assert 0 <= j < n
            g[i].append(j)
            g[j].append(i)
        assert min(distances(g,0))==0 # connected, n-1 edges
        a,F = profiles(g,w['rooted'],True)
        b,G = profiles(g,w['halves'],False)
        print(w['name'],n,a,b,max(a,b),sum(F if a>=b else G),w['ops'].get('six',0))
