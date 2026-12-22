"""Check the saved colourings for clique size four. Standard library only.
Each line of ds4_hosts.txt is a, b, n, N and one digit per pair (1 blue, 0 red).
The colouring must have no blue clique on n vertices and no red D(a,b).
Also check the colouring that excludes the nine-vertex tree named in PROOF.md.
Written while this folder was prepared."""
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
for line in (here/'ds4_hosts.txt').read_text().splitlines():
    a, b, n, N, word = line.split()
    a, b, n, N = int(a), int(b), int(n), int(N)
    k = a+b+2
    pairs = list(combinations(range(N), 2))
    assert len(word) == len(pairs) and set(word) <= {'0', '1'}
    assert n == 4 and N == (k-1)*(n-1)+1
    red = {p for p, c in zip(pairs, word) if c == '0'}
    assert all(any(p in red for p in combinations(q, 2)) for q in combinations(range(N), n))
    for l, r in red:
        before = sum((x, r) in red for x in range(l))
        after = sum((l, x) in red for x in range(r+1, N))
        assert before < a or after < b
    print(f'D({a},{b}) of order {k} is not 4-good: colouring on {N} vertices verified')

tree = [(1,5),(2,5),(2,6),(3,5),(4,5),(4,7),(4,8),(4,9)]
word = '01122343444111410'
assert word in (here/'hosts_k9.txt').read_text().split() and len(word) == 17
red = lambda x, y: (int(word[x])-int(word[y])) % 5 in (0, 1, 4)
assert all(red(x,y) or red(x,z) or red(y,z) for x, y, z in combinations(range(17), 3))
assert not any(all(red(c[x-1], c[y-1]) for x, y in tree) for c in combinations(range(17), 9))
print('the nine-vertex tree of PROOF.md is not 3-good: colouring on 17 vertices verified')
