"""Common tools: the class C = Av(B), simplicity test, generation by inserting a new maximum."""
from itertools import combinations
B = ["2341","25314","42513","42531","45213","45231","52314","642135","642153"]
BT = [tuple(int(c) for c in s) for s in B]

def std(seq):
    s = sorted(seq); r = {v:i+1 for i,v in enumerate(s)}
    return tuple(r[v] for v in seq)

def contains(p, q):
    k = len(q)
    if k > len(p): return False
    for idx in combinations(range(len(p)), k):
        if std([p[i] for i in idx]) == q: return True
    return False

def contains_with(p, q, m):
    """does p contain q in an occurrence using position m"""
    k = len(q); n = len(p)
    if k > n: return False
    others = [i for i in range(n) if i != m]
    for idx in combinations(others, k-1):
        ii = sorted(idx + (m,))
        if std([p[i] for i in ii]) == q: return True
    return False

def in_class_slow(p):
    return not any(contains(p, q) for q in BT)

def is_simple(p):
    n = len(p)
    if n <= 2: return True
    for i in range(n):
        mn = mx = p[i]
        for j in range(i+1, n):
            if p[j] < mn: mn = p[j]
            if p[j] > mx: mx = p[j]
            if j-i+1 < n and mx-mn == j-i: return False
    return True

def class_perms(N):
    """yield lists level[n] of all perms of size n in C, n<=N (insert new max)."""
    level = [(1,)]
    out = {1: level}
    for n in range(1, N):
        nxt = []
        for p in level:
            for m in range(n+1):
                q = p[:m] + (n+1,) + p[m:]
                if not any(contains_with(q, b, m) for b in BT): nxt.append(q)
        level = nxt; out[n+1] = level
    return out

def sortable_intervals(p):
    """Machine-based criterion (derived independently of the basis): blocks = maximal runs of
    consecutive values v+1 before v; each block that is not a singleton right-to-left minimum
    occupies a stack on [pos(max), max pos of values <= max]; sortable iff no 3 intervals overlap."""
    n = len(p); pos = [0]*(n+2)
    for i,v in enumerate(p): pos[v] = i
    ivs = []; a = 1
    while a <= n:
        b = a
        while b+1 <= n and pos[b+1] < pos[b]: b += 1
        s = pos[b]; e = max(pos[v] for v in range(1, b+1))
        if not (a == b and e == s): ivs.append((s, e))
        a = b+1
    load = [0]*(n+1)
    for s,e in ivs:
        for t in range(s, e+1): load[t] += 1
    return max(load) <= 2
