#!/usr/bin/env python3
"""Exact test of the potential in special-classes.md, section 7. Standard library, integers only.
Item i has old position i and new position p[i]. eps is stored times 3. For every grid gap (s,t) some value
e in {0,3} must satisfy  sum_{A}(eps-e) + sum_{B}(e-eps) >= |A|+|B|  with A={x<=s,y>t}, B={x>s,y<=t}."""
import itertools, random, sys

def potential(p):
    n = len(p); inv = [0]*n
    for i, y in enumerate(p): inv[y] = i
    up = lambda i: p[i] > i
    part = {}; seen = {i: [] for i in range(n)}; joint = set()
    def link(u, d):
        part[u] = d; part[d] = u; seen[u].append(d); seen[d].append(u)
    for s in range(n):
        a, b = s, inv[s]                 # a has old position s, b has new position s
        if a == b: continue
        if up(a) and up(b):              # up item b ends, a starts
            link(a, part.pop(b))
        elif up(a) and not up(b):        # both start
            link(a, b)
        elif not up(a) and up(b):        # down item a ends, up item b ends
            if part[a] == b: joint.add(a); del part[a], part[b]
            else:
                u, d = part.pop(a), part.pop(b); link(u, d)
        else:                            # down item a ends, b starts
            link(part.pop(a), b)
    eps = []
    for i in range(n):
        if p[i] == i: eps.append(1)
        elif up(i): eps.append(2 + (len(seen[i]) > 1))
        else: eps.append(1 if len(seen[i]) == 1 and i not in joint else 0)
    return eps

def ok(p):
    n = len(p); e = potential(p)
    for s in range(-1, n):
        for t in range(-1, n):
            A = [e[i] for i in range(s+1) if p[i] > t]; B = [e[i] for i in range(s+1, n) if p[i] <= t]
            if max(sum(A)-sum(B), sum(A)-3*len(A)+3*len(B)-sum(B)) < len(A)+len(B): return False
    return True

if __name__ == '__main__':
    for n in range(1, 9):
        c = 0
        for p in itertools.permutations(range(n)):
            c += 1
            if not ok(p): sys.exit('FAILED %s' % (p,))
        print('n', n, 'all', c, 'permutations passed', flush=True)
    random.seed(5)
    for r in range(3000):
        n = random.randint(9, 24); p = list(range(n))
        if r % 2: random.shuffle(p)
        else:
            for _ in range(random.randint(1, 12)):
                i, j = random.randrange(n), random.randrange(n); p.insert(j, p.pop(i))
        if not ok(p): sys.exit('FAILED %s' % (p,))
    print('3000 random permutations up to n=24 passed')
