"""Independent integer certificate verifier, Python >=3.10, standard library only."""
from itertools import combinations
from collections import Counter
import json
from pathlib import Path
import sys

CASES = (7, 8, 9, 11, 13)

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def verify_words(words, expected):
    require(type(words) is list, 'expected a list')
    require(all(type(x) is str and x and set(x) <= {'0','1'} for x in words),
            'not binary')
    require(Counter(map(len, words)) == expected, 'wrong profile')
    # Align each pair on the left. A zero XOR includes proper prefix conflicts.
    data = [(len(x), int(x, 2)) for x in sorted(words, key=len)]
    for (i, x), (j, y) in combinations(data, 2):
        diff = x ^ (y >> (j-i))
        require(diff != 0, 'prefix or duplicate')
        require(diff.bit_count() >= 2, 'one-bit conflict')
    return sum(i for i, _ in data)

def exclude_cheaper(n, target):
    # Exhaust all depths and multiplicities costing strictly less than target.
    # Only the two elementary counting lemmas of the proof enter here.
    for s in range(1, (target-1)//n + 1):
        rows = 2**(s-1)
        require(n > rows, 'one depth not excluded')
        for a in range(1, min(n-1, rows)+1):
            k = rows-a
            # If there are m doubled rows, their closed balls fit in k rows.
            # Test initial m only. Omitting larger m weakens the bound safely.
            rmax = k
            for m in range(1, min(s,k)+1):
                if (s-1)*m + 1 - m*(m-1)//2 > k:
                    rmax = m-1
                    break
            b = n-a
            for d in range(1, (target-1-s*n)//b + 1):
                require(b > (k+rmax)*2**(d-1),
                        f'unexcluded profile {(s, a, s+d, b)}')

def verify(obj, h):
    require(type(obj) is dict and set(obj) == {'h','two','three'}, 'wrong fields')
    require(type(obj['h']) is int and obj['h'] == h and h in CASES, 'wrong parameter')
    n = 2**(h-1)+h
    t = verify_words(obj['two'], {h:n-2*h, h+2:2*h})
    c = verify_words(obj['three'], {h:n-2*h, h+1:1, h+2:2*h-1})
    require(t == h*n + 4*h and c+1 == t, 'wrong totals')
    exclude_cheaper(n, t)
    return n, c, t

if __name__ == '__main__':
    print('h N witness best_two')
    for h in map(int, sys.argv[1:] or CASES):
        print(h, *verify(json.loads(Path(f'certificates/{h}.json').read_text()), h))
