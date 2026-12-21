"""Build independent witnesses for each feature count via unweighted blossom search."""
from math import comb
from collections import deque


def perfect(graph):
    n = len(graph)
    mate = [-1] * n

    def augment(root):
        pred = [-1] * n
        base = list(range(n))
        queue = deque([root])
        outer = {root}

        def ancestors(x):
            while True:
                x = base[x]
                yield x
                if x == root:
                    return
                x = pred[mate[x]]

        def shrink(v, w):
            # Contract the two alternating paths to their common base.
            branch = set(ancestors(v))
            top = next(x for x in ancestors(w) if x in branch)
            inside = set()
            for a, b in [(v, w), (w, v)]:
                while base[a] != top:
                    inside.update((base[a], base[mate[a]]))
                    pred[a] = b
                    b = mate[a]
                    a = pred[b]
            for i in range(n):
                if base[i] in inside:
                    base[i] = top
                    if i not in outer:
                        queue.append(i)
                        outer.add(i)

        while queue:
            v = queue.popleft()
            for w in graph[v]:
                if base[v] == base[w] or mate[v] == w:
                    continue
                if w in outer:
                    shrink(v, w)
                elif pred[w] == -1:
                    pred[w] = v
                    if mate[w] == -1:
                        while w != -1:
                            a = pred[w]
                            mate[w], mate[a], w = a, w, mate[a]
                        return
                    outer.add(mate[w])
                    queue.append(mate[w])
        raise ValueError('augmenting path missing')

    for i in range(n):
        if mate[i] < 0:
            augment(i)
    assert all(j in graph[i] and mate[j] == i for i, j in enumerate(mate))
    return mate


def solve(m, ell):
    t = 2 * ell
    r = m // 2
    layers = [[x for x in range(1 << m) if x.bit_count() == j]
              for j in range(r+1)]
    k = next(j for j in range(1, r+1) if len(layers[j]) >= t) - 1
    labels, graph = [], []

    def node(x):
        labels.append(x)
        graph.append([])
        return len(graph)-1

    def edge(v, w):
        graph[v].append(w)
        graph[w].append(v)

    starts = [node(x) for x in layers[k]] if k else []
    starts.extend(node(0) for _ in range(t-len(starts)))
    prev = starts
    for layer in layers[k+1:]:
        nxt = []
        for x in layer:
            i, o = node(x), node(x)
            edge(i, o)
            for v in prev:
                if not labels[v] & ~x:
                    edge(v, i)
            nxt.append(o)
        prev = nxt
    for v in prev:
        for w in prev:
            if v < w and not labels[v] & labels[w]:
                edge(v, w)

    mate = perfect(graph)
    chains, ends = [], {}
    for v in starts:
        path = [labels[v]]
        for j in range(k+1, r+1):
            v = mate[v]+1
            path.append(labels[v])
        ends[v] = len(chains)
        if not path[0] and k:
            path[0] = path[1] & (path[1]-1)
        chains.append(path)
    # Descend through saturated levels with ordinary bipartite matchings.
    for j in range(k-1, 0, -1):
        chosen = {}

        def place(x, visited):
            for i, path in enumerate(chains):
                if i not in visited and x & path[0] == x:
                    visited.add(i)
                    if i not in chosen or place(chosen[i], visited):
                        chosen[i] = x
                        return True
            return False

        for x in layers[j]:
            if not place(x, set()):
                raise ValueError('downward matching failed')
        for i, path in enumerate(chains):
            path.insert(0, chosen.get(i, path[0] & (path[0]-1)))

    def order(path):
        return ''.join(str((x ^ y).bit_length()-1)
                       for x, y in zip([0]+path, path) if y)

    for v, i in ends.items():
        w = mate[v]
        if v < w:
            gap = ((1 << m)-1) ^ labels[v] ^ labels[w]
            yield order(chains[i])+order([gap])+order(chains[ends[w]])[::-1]


if __name__ == '__main__':
    for size in (8, 9):
        for count in range(1, comb(size, size//2)//2 + 1):
            print(size, count, *solve(size, count))
