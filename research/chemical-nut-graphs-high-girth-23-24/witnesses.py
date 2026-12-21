"""Small independent lower-bound check. Does not certify exhaustion."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read(code):
    n = ord(code[0]) - 63
    require(n in range(21, 25), 'order')
    bits = ''
    for c in code[1:]:
        require(63 <= ord(c) <= 126, 'graph6 character')
        bits += format(ord(c)-63, '06b')
    m = n*(n-1)//2
    require(len(bits) == 6*((m+5)//6) and '1' not in bits[m:], 'graph6 length/padding')
    graph = [set() for _ in range(n)]
    for i, j in combinations(range(n), 2):
        if bits[j*(j-1)//2+i] == '1':
            graph[i].add(j)
            graph[j].add(i)
    return graph


def distance(graph, a, b):
    # Distance after deleting both directions of edge ab.
    q = deque([(a, 0)])
    seen = {a}
    while q:
        u, d = q.popleft()
        if u == b:
            return d
        for v in graph[u] - seen:
            if u == a and v == b:
                continue
            q.append((v, d+1))
            seen.add(v)
    return len(graph)


def minor(graph):
    # Ordinary rational elimination, deleting the last vertex.
    m = len(graph)-1
    a = [[Fraction(j in graph[i]) for j in range(m)] for i in range(m)]
    det = Fraction(1)
    for i in range(m):
        r = next((k for k in range(i, m) if a[k][i]), None)
        if r is None:
            return 0
        if r != i:
            a[r], a[i] = a[i], a[r]
            det *= -1
        det *= a[i][i]
        for k in range(i+1, m):
            if a[k][i]:
                t = a[k][i]/a[i][i]
                a[k] = [x - t*y for x, y in zip(a[k], a[i])]
    return det


def verify(lines):
    distinct = set()
    result = Counter()
    for line in lines:
        code, *fields = line.split()
        g = read(code)
        s, t, d, *x = map(int, fields)
        n = len(g)
        require(all(2 <= len(row) <= 3 for row in g), 'degree')
        require(sum(len(row) == 3 for row in g) == t, 'cubic count')
        seen = {0}
        for _ in g:
            seen |= set().union(*(g[i] for i in seen))
        require(len(seen) == n, 'connectivity')
        girth = 1 + min(distance(g, i, j) for i in range(n) for j in g[i] if i < j)
        require(s == girth and 8 <= s <= n, 'girth')
        require(d != 0 and d == minor(g), 'minor')
        require(len(x) == n and all(x) and gcd(*x) == 1 and x[-1] > 0, 'vector')
        require(all(sum(x[j] for j in row) == 0 for row in g), 'kernel')
        # Invariant by induction under every vertex relabelling.
        colours = [1]*n
        for _ in range(4):
            colours = [(23*c + sum(colours[j]**2 for j in row)) % 1000000007
                       for row, c in zip(g, colours)]
        tag = (n, sum(c*c for c in colours))
        require(tag not in distinct, 'tag collision')
        distinct.add(tag)
        result[n, s] += 1
    return result


if __name__ == '__main__':
    lines = Path('positives.txt').read_text().splitlines()
    counts = verify(lines)
    require(counts == {(21, 8): 5, (21, 9): 1, (23, 8): 46, (23, 9): 13,
                       (24, 8): 2, (24, 9): 2}, 'claimed lower bounds')
    print('Verified positive witnesses by (order, exact girth)', sorted(counts.items()))
    wrong = lines[0].split()
    wrong[4] = str(-int(wrong[4]))
    for corrupt, reason in [([' '.join(wrong)], 'kernel'), ([lines[0]]*2, 'tag collision')]:
        try:
            verify(corrupt)
        except ValueError as e:
            require(str(e) == reason, 'unexpected mutation error')
            print('Rejected mutation', e)
        else:
            raise RuntimeError('missed mutation')
