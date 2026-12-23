"""Definitions used by every Python check here. Written from the paper's definitions; shares nothing with the search code.

agents 0..n-1; lists[a] = objects agent a strictly prefers to its own, best first (its own object comes next, then the
unacceptable ones). An allocation is a tuple z, z[a] = object received. `legal(c)` says whether trading cycle c is legal.
Cycles are written as tuples starting at their smallest agent: (0,3,2,1) is 0->3->2->1->0."""
import itertools
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts

def cycles_of(z, members=None):
    left = set(range(len(z)) if members is None else members); out = []
    while left:
        s = min(left); c = [s]; left.discard(s); u = z[s]
        while u != s:
            c.append(u); left.discard(u); u = z[u]
        if len(c) > 1: out.append(tuple(c))
    return out

def rank(lists, a, obj):
    l = lists[a]
    return l.index(obj) if obj in l else (len(l) if obj == a else 10**6)

def permutations_from(options):
    """all ways to pick distinct objects, one per agent, agent k choosing from options[k]"""
    agents = sorted(options)
    def go(k, used, acc):
        if k == len(agents): yield dict(acc); return
        for o in options[agents[k]]:
            if o not in used: yield from go(k+1, used | {o}, acc + [(agents[k], o)])
    yield from go(0, frozenset(), [])

def allocations(lists, legal):
    n = len(lists)
    for d in permutations_from({a: list(lists[a]) + [a] for a in range(n)}):
        z = tuple(d[a] for a in range(n))
        if all(legal(c) for c in cycles_of(z)): yield z

def blocked(lists, legal, z):
    """is there a coalition S that can redistribute ITS OWN objects by legal cycles, nobody in S worse, someone better?"""
    n = len(lists)
    better = {a: [o for o in list(lists[a]) + [a] if rank(lists, a, o) <= rank(lists, a, z[a])] for a in range(n)}
    for r in range(1, n+1):
        for S in itertools.combinations(range(n), r):
            opts = {a: [o for o in better[a] if o in S] for a in S}
            if any(not v for v in opts.values()): continue
            for d in permutations_from(opts):
                if all(d[a] == z[a] for a in S): continue
                full = tuple(d.get(a, a) for a in range(n))
                if all(legal(c) for c in cycles_of(full, S)): return True
    return False

def core(lists, legal): return [z for z in allocations(lists, legal) if not blocked(lists, legal, z)]

def is_improvement(before, after, i):
    """object i moves up (or stays) in everyone else's list; nothing else changes; agent i's own list is unchanged"""
    if before == after or list(before[i]) != list(after[i]): return False
    for a in range(len(before)):
        if a == i: continue
        b, c = list(before[a]), list(after[a])
        if len(set(b)) != len(b) or len(set(c)) != len(c) or a in b or a in c: return False
        # with own object and the tail in place, removing i must give the same order
        if [o for o in b if o != i] != [o for o in c if o != i]: return False
        if rank(after, a, i) > rank(before, a, i): return False
    return True

def digraph_cycles(*profiles):
    """all simple cycles (length >= 2) using arcs that are acceptable in at least one of the profiles"""
    n = len(profiles[0]); arcs = [set() for _ in range(n)]
    for L in profiles:
        for a in range(n): arcs[a] |= set(L[a])
    out = []
    def go(s, path):
        for w in sorted(arcs[path[-1]]):
            if w == s and len(path) > 1: out.append(tuple(path))
            elif w > s and w not in path: go(s, path + [w])
    for s in range(n): go(s, [s])
    return out

def all_cycles(n):
    return [(c[0],)+p for k in range(2, n+1) for c in itertools.combinations(range(n), k) for p in itertools.permutations(c[1:])]
