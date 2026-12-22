"""Three more pairs for r=n-10: orders 42, 70 and 126. Whole numbers only.

Written by the page builder without using the referee's programs.
"""
from pathlib import Path
from math import comb
if not __debug__: raise SystemExit("run without -O and without PYTHONOPTIMIZE")


def adjacency(v, edges):
    A = [[] for _ in range(v)]
    for a, b in edges:
        A[a].append(b)
        A[b].append(a)
    assert all(len(set(x)) == len(x) == 3 for x in A)
    return A


def lcf(jumps, times):
    v = len(jumps)*times
    edges = {frozenset((i, (i+1) % v)) for i in range(v)}
    edges |= {frozenset((i, (i+jumps[i % len(jumps)]) % v)) for i in range(v)}
    return adjacency(v, [tuple(e) for e in edges])


def girth(A):
    best = len(A)+1
    for s in range(len(A)):
        dist = {s: 0}
        parent = {s: None}
        queue = [s]
        for a in queue:
            for b in A[a]:
                if b not in dist:
                    dist[b], parent[b] = dist[a]+1, a
                    queue.append(b)
                elif parent[a] != b:
                    best = min(best, dist[a]+dist[b]+1)
        assert len(dist) == len(A)      # connected
    return best


def even_traces(A, top):
    """traces of A^2, A^4, ..., A^(2 top)"""
    out = [0]*top
    for s in range(len(A)):
        x = [0]*len(A)
        x[s] = 1
        for k in range(top):
            x = [sum(x[b] for b in row) for row in A]
            out[k] += sum(c*c for c in x)
    return out


def bipartite(A):
    side = {0: 0}
    queue = [0]
    for a in queue:
        for b in A[a]:
            if b not in side:
                side[b] = 1-side[a]
                queue.append(b)
    return all(side[a] != side[b] for a in range(len(A)) for b in A[a])


def multiply(f, g):                     # ascending coefficients
    out = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += a*b
    return out


def expand(factors):
    out = [1]
    for f, times in factors:
        for _ in range(times):
            out = multiply(out, f)
    return out


def squares_polynomial(traces, half):
    """prod(u - lambda^2) over one eigenvalue of each pair, by Newton's identities"""
    s = [None]+[x//2 for x in traces]
    e = [1]
    for k in range(1, half+1):
        total = sum((-1)**(i-1)*e[k-i]*s[i] for i in range(1, k+1))
        assert total % k == 0
        e.append(total//k)
    return [(-1)**(half-i)*e[half-i] for i in range(half+1)]


# factors of Q_v(u), each as (ascending coefficients, multiplicity)
Q = {
    42: [([0, 1], 2), ([-1, 1], 1), ([-2, 1], 2), ([-5, 1], 4), ([2, -5, 1], 4), ([-4, 20, -9, 1], 1)],
    70: [([-1, 1], 4), ([-2, 1], 1), ([-6, 1], 1), ([2, -6, 1], 5), ([3, -6, 1], 4), ([6, -6, 1], 5)],
    126: [([0, 1], 14), ([-2, 1], 27), ([-6, 1], 21)],
}


def confirm(v, A):
    assert len(A) == v and bipartite(A)
    q = expand(Q[v])
    assert len(q) == v//2 and q[-1] == 1
    assert squares_polynomial(even_traces(A, v//2), v//2) == multiply(q, [-9, 1])


# order 126: Tutte's 12-cage; order 70: the Harries graph, one of the three 10-cages
A = lcf([17, 27, -13, -59, -35, 35, -11, 13, -53, 53, -27, 21, 57, 11, -21, -57, 59, -17], 7)
assert girth(A) == 12
confirm(126, A)
print("order 126: girth 12, polynomial confirmed")
A = lcf([-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29], 5)
assert girth(A) == 10
confirm(70, A)
print("order 70: girth 10, polynomial confirmed")

# order 42: 2510 pairwise nonisomorphic graphs, as many as OEIS A260813 counts
graphs = []
for line in Path(__file__).with_name("order42.txt").read_text().split():
    # each vertex 0..20 has three neighbours 21..41, one base-32 digit each
    x = [int(c, 32) for c in line]
    assert len(x) == 63 and max(x) < 21
    A = adjacency(42, [(i//3, 21+c) for i, c in enumerate(x)])
    assert girth(A) >= 8
    graphs.append(A)


def fingerprint(A):
    out = []
    for s in range(42):
        columns = [[0]*42]
        columns[0][s] = 1
        for _ in range(12):
            x = columns[-1]
            columns.append([sum(x[b] for b in row) for row in A])
        out.append(tuple(sorted(zip(*columns[1:]))))
    return hash(tuple(sorted(out))), tuple(sorted(hash(x) for x in out))


assert len(graphs) == 2510 == len({fingerprint(A) for A in graphs})
traces = sorted((even_traces(A, 21), i) for i, A in enumerate(graphs))
eight = [(t[3]-543*42)//16 for t, _ in traces]
assert eight == sorted(eight) and eight[0] == 56 and eight.count(56) == 13
assert traces[0][0] < traces[1][0]
print("order 42: 2510 classes, least number of 8-cycles 56, attained by 13 classes")
print("traces 10 and 12 of the first three:", [t[4:6] for t, _ in traces[:3]])
confirm(42, graphs[traces[0][1]])
print("order 42: least trace sequence is unique, polynomial confirmed")

# the general substitution x^2-(p-3)^2 = p t (p t + 2p - 6), at more points than its degree
for p in (21, 35, 63):
    for t in range(1, 5):
        assert (p*t+p-3)**2-(p-3)**2 == p*t*(p*t+2*p-6)
