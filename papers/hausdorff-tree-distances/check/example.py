"""The example of Figure 1: every refinement, every triplet, and the Hausdorff distance from its definition."""
from itertools import combinations
from trees import *

A = ((('a', 'b'), 'c'), 'd')
B = (('a', 'c'), 'b', 'd')
name = lambda t: '(' + ','.join(map(name, t)) + ')' if type(t) is tuple else t
def show(t, s):
    k = pair(lca_depths(t, 'abcd'), *('abcd'.index(x) for x in s))
    x, y, w = s
    return [f'{x}{y}|{w}', f'{x}{w}|{y}', f'{y}{w}|{x}', '-'][k]

FA, FB = full_refinements(A), full_refinements(B)
FB.sort(key=lambda t: triplets(t, 'abcd'))
assert FA == [A] and len(FB) == 3
print('A =', name(A), '  B =', name(B))
print(f'{"tree":17}', *(f'{"".join(s):5}' for s in combinations('abcd', 3)), 'distance from A')
for t, label in [(A, 'A'), (B, 'B')] + [(R, 'R') for R in FB]:
    print(f'{label} {name(t):15}', *(f'{show(t, s):5}' for s in combinations('abcd', 3)), distance(A, t) if label != 'B' else '')
d = [[distance(s, t) for t in FB] for s in FA]
one, two = max(map(min, d)), max(map(min, zip(*d)))
print('nearest', min(d[0]), ' farthest', max(d[0]), ' two directions of (1):', one, two, ' Hausdorff distance', max(one, two))
assert (one, two) == (1, 3)
