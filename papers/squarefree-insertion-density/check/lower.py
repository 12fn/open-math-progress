"""Second program for the four finite facts of Section 4, with a different method for fact 4.

It builds the blocks from the pieces (through blocks.txt, which blocks.py compares with them). For each distance d it
finds the long runs of positions j with w[j] = w[j+d]. A square that contains an inserted letter must begin or end one of
its two matching parts at such a run (see the comment in check())."""
import re
import sys
from itertools import permutations, product
from os.path import commonprefix
from pathlib import Path

L, SHORT = 1080, 1239


def need(ok, what):
    if not ok:
        print('FAILED:', what)
        sys.exit(1)


square = re.compile(r'(.+)\1').search
lines = Path(sys.argv[1]).read_text().split('\n')
H = dict(zip('012', lines[:3]))
G = {x: set(map(int, t.split())) for x, t in zip('012', lines[3:6])}
for x in '012':
    need(len(H[x]) == L and len(G[x]) == 264 and 0 <= min(G[x]) and max(G[x]) < L, 'data')

pairs = [u + v for u, v in permutations(H.values(), 2)]
a = max(len(commonprefix(t)) for t in permutations(H.values(), 2))
b = max(len(commonprefix([s[::-1] for s in t])) for t in permutations(H.values(), 2))
print('fact 1: longest common prefix', a, 'longest common suffix', b)
need((a, b) == (324, 555), 'fact 1')
where = {}
for s in pairs:
    for i in range(L):
        need(where.setdefault(s[i:i + 620], i) == i, 'fact 2')
for i in range(L):
    need({s[i:i + 10] for s in pairs}.isdisjoint(s[i + 1:i + 11] for s in pairs), 'fact 3')
print('facts 2 and 3 hold')


def check(w, edits):
    """No square of half-length at most SHORT with the inserted letter in its first half.

    Let the new letter x stand at gap g, with a letters of its half before it and b = p-1-a after it. Then
    w[g-a:g] matches at distance p-1 and w[g:g+b] matches at distance p. One of a, b is at least (p-1)/2.
    The first match ends exactly at g and the second begins exactly at g, because x differs from both neighbours."""
    n = len(w)

    def candidate(g, p):
        if g not in edits or g + p > n or p > SHORT:
            return
        x = w[g + p - 1]
        if x in w[g - 1:g + 1]:
            return
        for a in range(min(p - 1, g) + 1):
            if a and w[g - a] != w[g + p - 1 - a]:
                break
            if g + 2 * p - 1 - a > n:
                continue
            need(w[g - a:g] + x + w[g:g + p - 1 - a] != w[g + p - 1 - a:g + 2 * p - 1 - a], 'fact 4, insertion')

    for d in range(1, min(n, SHORT + 1)):
        step = max(1, d // 2)
        for j in range(0, n - d, step):         # every run of at least step positions contains a multiple of step
            if w[j] != w[j + d]:
                continue
            lo = j
            while lo and w[lo - 1] == w[lo - 1 + d]:
                lo -= 1
            hi = j + 1
            while hi < n - d and w[hi] == w[hi + d]:
                hi += 1
            need(hi - lo < d, 'fact 4, unchanged image')
            if hi - lo >= step:
                candidate(hi, d + 1)
                if d > 1:
                    candidate(lo, d)


for k in range(1, 5):
    count = 0
    src = [''.join(s) for s in product('012', repeat=k) if not square(''.join(s))]
    for s in src:
        w = ''.join(H[c] for c in s)
        edits = {L * i + j for i, c in enumerate(s) for j in G[c]} - {0}
        count += len(edits)
        check(w, edits)
        check(w[::-1], {len(w) - g for g in edits})
    print('fact 4: source length %d, %d sources, %d single insertions, no square' % (k, len(src), count))
    need(count == len(src) * (264 * k - 1), 'number of insertions')
