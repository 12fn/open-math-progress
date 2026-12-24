"""The ten-vertex example of the paper and the README, and the smallest trees of this kind.

Every step uses the definition only. The list of trees is read from data/optima.tsv."""
from collections import defaultdict
from itertools import combinations, permutations


def matrix(parents):
    """Distances in the tree with vertices 0..n-1, where parents[i-1] < i is the parent of i."""
    n = len(parents)+1
    D = [[0]*n for _ in range(n)]
    for i, p in enumerate(parents, 1):
        for j in range(i):
            D[i][j] = D[j][i] = D[p][j]+1
    return D


def profile(D, S):
    return sorted(D[i][j] for i, j in combinations(S, 2))


def congruent(D, A, B):
    k = len(A)
    return any(all(D[A[i]][A[j]] == D[q[i]][q[j]] for i in range(k) for j in range(i)) for q in permutations(B))


# Path 1-2-3-4-5-6-7, leaves p and q at 4, leaf r at 5.
names = '1234567pqr'
D = matrix([0, 1, 2, 3, 4, 5, 3, 3, 4])
A, B = '146pq', '2357r'
for S in (A, B):
    V = [names.index(x) for x in S]
    print('set', ' '.join(S), ' distances', *profile(D, V))
    print('  ', ', '.join(f'{x}{y}:{D[names.index(x)][names.index(y)]}' for x, y in combinations(S, 2)))
VA, VB = ([names.index(x) for x in S] for S in (A, B))
assert profile(D, VA) == profile(D, VB) and sorted(VA+VB) == list(range(10))
print('one set is a copy of the other (some bijection keeps all distances):', congruent(D, VA, VB))

# In which small trees is no largest pair made of two copies of the same set?
print('order, trees, trees in which every largest pair consists of two sets that are not copies:')
found = defaultdict(list)
total = defaultdict(int)
for line in open('data/optima.tsv').read().splitlines()[2:]:
    n, _, parents, h = line.split('\t')[:4]
    n, h = int(n), int(h)
    if n > 10:
        break
    total[n] += 1
    D1 = matrix([int(x) for x in parents.split(',')])
    classes = defaultdict(list)
    for S in combinations(range(n), h):
        classes[tuple(profile(D1, S))].append(S)
    if not any(set(X).isdisjoint(Y) and congruent(D1, X, Y)
               for c in classes.values() for X, Y in combinations(c, 2)):
        found[n].append(sorted(map(sorted, D1)) == sorted(map(sorted, D)))
for n in total:
    print(n, total[n], len(found[n]))
assert found[10].count(True) == 1 and not any(found[n] for n in range(10))
print('the example is one of them')
