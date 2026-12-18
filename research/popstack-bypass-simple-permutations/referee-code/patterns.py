import itertools, sys
sys.path.insert(0, '.')
from check import load
B = ['2341','25314','42513','42531','45213','45231','52314','642135','642153']
B = [tuple(int(c) for c in b) for b in B]
def std(s):
    r = sorted(s); return tuple(r.index(v)+1 for v in s)
def contains(pi, pat):
    k = len(pat)
    return any(std([pi[i] for i in c]) == pat for c in itertools.combinations(range(len(pi)), k))
for n in range(1, 9):
    S = set(load(f'sort{n}.txt'))
    av = {pi for pi in itertools.permutations(range(1, n+1)) if not any(contains(pi, b) for b in B if len(b) <= n)}
    print(n, len(S), len(av), S == av)
