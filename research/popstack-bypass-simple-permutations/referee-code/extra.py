import itertools, sys
sys.path.insert(0, '.')
from check import canonical, word, is_simple, load
# exceptional family
for k in range(2, 7):
    n = 2*k+1
    pi = [k+1]
    for i in range(k):
        pi += [2*k+1-i, k-i]
    # pi = k+1, 2k+1, k, 2k, k-1, ..., k+2, 1
    pi = tuple(pi)
    assert sorted(pi) == list(range(1, n+1)), pi
    ok, _ = canonical(pi)
    w = word(pi)
    exp = 'nu' + 'ab'*(k-2) + 'abQ'
    print(k, pi, ok, w, w == exp, 'simple' if is_simple(pi) else 'not simple',
          'first n-1 interval:', max(pi[:-1]) - min(pi[:-1]) == n-2)
# Lemma 1.2 at n=10 (all 10! perms) vs exhaustive
S = set(load('sort10.txt'))
bad = 0; cnt = 0
for pi in itertools.permutations(range(1, 11)):
    ok, _ = canonical(pi)
    cnt += ok
    if ok != (pi in S):
        bad += 1
print('Lemma 1.2 n=10: canonical sortable', cnt, 'exhaustive', len(S), 'mismatches', bad)
