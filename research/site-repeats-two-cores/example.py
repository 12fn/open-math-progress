"""The two worked examples of the README."""
from itertools import combinations
from sites import Tree, gadget, load, optimum

print('Example 1: Figure 1 of Baar and coauthors, tree ((a,b),(c,d))')
t = Tree()                                 # columns are sites 1, 2, 3, 4, 5
ab = t.join(t.leaf('GGCCG'), t.leaf('AAGGA'))
cd = t.join(t.leaf('CTCGT'), t.leaf('GCAGC'))
t.join(ab, cd)
p = t.patterns()
for A in [(1, 2, 5), (1, 3), (1, 2)]:
    B = tuple(s for s in range(1, 6) if s not in A)
    print('  cores', A, B, 'loads', *(load(p, [s - 1 for s in X]) for X in (A, B)))
print('  one core for everything:', load(p, range(5)))
print('  smallest possible largest load for two cores:', optimum(p, 5, 2))

print('Example 2: six sites, two triangles 123 and 456 joined by the edge 34')
edges = [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)]
t = Tree()                                 # as in the proof, but each edge once
top = t.leaf('ACACAC')
top = t.join(top, t.leaf('AACCAA'))
top = t.join(top, t.leaf('AAAACC'))
for e in edges:
    x = t.leaf(''.join('AC'[v in e] for v in range(6)))
    top = t.join(top, t.join(x, t.leaf('A' * 6)))
p = t.patterns()
print('  rows', len(t.rows))
for A in [(1, 2, 3), (1, 2, 4)]:
    B = tuple(s for s in range(1, 7) if s not in A)
    crossing = sum((u + 1 in A) != (v + 1 in A) for u, v in edges)
    print('  cores', A, B, 'crossing edges', crossing,
          'loads', *(load(p, [s - 1 for s in X]) for X in (A, B)))
print('  smallest possible largest load for two cores:', optimum(p, 6, 2))
