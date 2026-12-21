"""Further evidence for a stronger question, using randomized downward matchings.
Top disjointness at odd sizes reuses the blossom routine from generate.py.
"""
from itertools import combinations
from math import comb
from random import Random
from generate import perfect

rng = Random(8734)


def top(m):
    r = m//2
    sets = [frozenset(t) for t in combinations(range(m), r)]
    if m % 2 == 0:
        return [(s, frozenset(range(m))-s) for s in sets if 0 in s]
    adj = [[j for j,b in enumerate(sets) if a.isdisjoint(b)] for a in sets]
    if len(sets) % 2:
        for nb in adj:
            nb.append(len(sets))
        adj.append(list(range(len(sets))))
    for ns in adj:
        rng.shuffle(ns)
    mate = perfect(adj)
    result, last = [], []
    for i,a in enumerate(sets):
        b = mate[i]
        if i < b:
            if b == len(sets):
                b = next(v for v in adj[i] if v < len(sets))
                last.append((a,sets[b]))
            else:
                result.append((a,sets[b]))
    return result + last


def trial(m, edges):
    # At odd width the extra pair containing a repeated endpoint must stay last.
    if comb(m,m//2) % 2:
        final = edges.pop()
        rng.shuffle(edges)
        edges.append(final)
    else:
        rng.shuffle(edges)
    rows = [list(pair) for pair in edges]
    for pair in rows:
        rng.shuffle(pair)
    paths = [[s] for pair in rows for s in pair]
    for j in range(m//2-1, 0, -1):
        w = comb(m,j)
        nbr = [[p[-1]-{x} for x in sorted(p[-1])] for p in paths]
        for opts in nbr:
            rng.shuffle(opts)
        # A perfect matching from the first w slots to the j-sets suffices.
        owner = {}
        def dfs(i, seen):
            for s in nbr[i]:
                if s in seen:
                    continue
                seen.add(s)
                if s not in owner or dfs(owner[s],seen):
                    owner[s] = i
                    return True
            return False
        if not all(dfs(i,set()) for i in range(w)):
            return None
        for s,i in owner.items():
            paths[i].append(s)
        for i in range(w,len(paths)):
            paths[i].append(nbr[i][0])
    def order(p):
        return [next(iter(s-t)) for s,t in zip(p, p[1:]+[set()])]
    result = []
    for a,b in zip(paths[::2], paths[1::2]):
        word = order(a)[::-1] + sorted(set(range(m))-a[0]-b[0]) + order(b)
        result.append(''.join(format(i,'x') for i in word))
    return result


if __name__ == '__main__':
    for m in [2,3,4,5,6,7,10,11,12]:
        pairs = top(m)
        for attempt in range(500):
            block = trial(m,pairs)
            if block:
                print(*block,sep='\n')
                break
        else:
            raise RuntimeError(f'no nested solution at m={m}')
