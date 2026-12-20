#!/usr/bin/env python3
"""Independent referee checker (written from scratch, shares no code with starpetersen/comp).
Builds GP(n,k) explicitly, colours it from a word of letters (rim, spoke, inner), and checks the star
condition by two different methods:
  M1: two-colour subgraph components must be paths with <= 3 edges (after checking properness);
  M2 (small n only): DFS enumeration of every path v0..v4 (distinct) and every 4-cycle, test <= 2 colours.
Also reconstructs the glued word for every n from the certificate exactly as the theorem prescribes."""
import json, sys
from collections import defaultdict

def gp_edges(n, k):
    assert n > 2 * k >= 2
    E = {}
    for i in range(n):
        E[('R', i)] = (('u', i), ('u', (i + 1) % n))
        E[('S', i)] = (('u', i), ('v', i))
        E[('C', i)] = (('v', i), ('v', (i + k) % n))
    # simple graph sanity: no loops / duplicate edges, cubic
    seen = set(); deg = defaultdict(int)
    for a, b in E.values():
        assert a != b
        key = frozenset((a, b)); assert key not in seen, ('dup', n, k); seen.add(key)
        deg[a] += 1; deg[b] += 1
    assert len(deg) == 2 * n and all(d == 3 for d in deg.values())
    return E

def colouring(word, n, k):
    E = gp_edges(n, k)
    col = {}
    for (t, i), (a, b) in E.items():
        r, s, c = word[i]
        col[frozenset((a, b))] = {'R': r, 'S': s, 'C': c}[t]
        assert 0 <= col[frozenset((a, b))] <= 4
    adj = defaultdict(list)
    for a, b in E.values():
        adj[a].append(b); adj[b].append(a)
    return adj, col

def m1(adj, col):
    # proper
    for v, nb in adj.items():
        cs = [col[frozenset((v, w))] for w in nb]
        if len(set(cs)) != len(cs):
            return False, ('improper', v)
    # for each colour pair, components of the 2-coloured subgraph
    for x in range(5):
        for y in range(x + 1, 5):
            sub = defaultdict(list)
            for e, c in col.items():
                if c in (x, y):
                    a, b = tuple(e); sub[a].append(b); sub[b].append(a)
            seen = set()
            for s in list(sub):
                if s in seen: continue
                stack = [s]; comp = []
                seen.add(s)
                while stack:
                    v = stack.pop(); comp.append(v)
                    for w in sub[v]:
                        if w not in seen: seen.add(w); stack.append(w)
                nedges = sum(len(sub[v]) for v in comp) // 2
                if nedges >= len(comp):   # cycle (proper => max deg 2)
                    return False, ('bicoloured cycle', x, y, comp)
                if nedges >= 4:
                    return False, ('bicoloured path >=4 edges', x, y, comp)
    return True, None

def m2(adj, col):
    for v0 in adj:
        for v1 in adj[v0]:
            for v2 in adj[v1]:
                if v2 == v0: continue
                if col[frozenset((v0, v1))] == col[frozenset((v1, v2))]:
                    return False, ('improper', v0, v1, v2)
                for v3 in adj[v2]:
                    if v3 in (v0, v1): continue
                    for v4 in adj[v3]:
                        if v4 in (v1, v2): continue  # v4 == v0 allowed (4-cycle)
                        cs = {col[frozenset(p)] for p in ((v0, v1), (v1, v2), (v2, v3), (v3, v4))}
                        if len(cs) <= 2:
                            return False, ('bicoloured', v0, v1, v2, v3, v4)
    return True, None

def load(path):
    d = json.load(open(path))
    W = {int(n): [tuple(l) for l in w] for n, w in d['W'].items()}
    return d['k'], d['a'], d['N0'], W

def word_for(n, k, a, N0, W):
    if n < N0 + a:
        return W[n]
    b = N0 + (n - N0) % a
    x = (n - b) // a
    return W[b] + W[a] * x

if __name__ == '__main__':
    path, nmax = sys.argv[1], int(sys.argv[2])
    m2max = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    k, a, N0, W = load(path)
    nmin = 4 if k == 1 else 2 * k + 1
    # certificate structure claims
    assert set(W) == set(range(nmin, N0 + a)), ('missing words', sorted(set(range(nmin, N0 + a)) - set(W)))
    assert all(len(W[n]) == n for n in W)
    assert N0 >= 8 * k and a >= 1
    for n in range(N0, N0 + a):
        for m in range(8 * k):
            assert W[n][m] == W[a][m % a], ('prefix', n, m)
    bad = []
    for n in range(nmin, nmax + 1):
        w = word_for(n, k, a, N0, W)
        assert len(w) == n
        adj, col = colouring(w, n, k)
        ok, why = m1(adj, col)
        if ok and n <= m2max:
            ok, why = m2(adj, col)
        if not ok:
            bad.append((n, why)); print('FAIL', k, n, why); 
    print(f'k={k} a={a} N0={N0}: checked n={nmin}..{nmax} (M2 up to {min(m2max,nmax)}): {"OK" if not bad else "FAIL %d" % len(bad)}')
