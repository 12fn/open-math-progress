"""A second proof of the upper bound: a prefix search with a correction for one 80-letter pattern (Section 6).

Finite lemma. Let H(i) = 6 if the 80 letters from position i on are a renaming of P, and 0 otherwise. In every
squarefree word of length n, for every position i with i >= 6 and n-i >= 163, some m with 1 <= m <= 162 satisfies
    weight of the m gaps after letters i, ..., i+m-1   <=   H(i) - H(i+m).
The program enumerates the prefixes of the 169 letters from position i-6 on. It tries each inequality with the least
possible value of H(i) and the largest possible value of H(i+m), given the prefix. This program recomputes everything
from scratch with a regular expression. upper80.cpp does the same search incrementally."""
import re
import sys
from itertools import permutations

P = '01020120212012101201020121021202102010210121021201020120212012101201021202102010'
patterns = [P.translate(str.maketrans('012', ''.join(t))) for t in permutations('012')]
square = re.compile(r'(.+)\1').search


def need(ok, what):
    if not ok:
        print('FAILED:', what)
        sys.exit(1)


def possible(s):
    """Can the word s be continued so that it starts with a renaming of P?"""
    return any(t.startswith(s[:80]) for t in patterns)


need(len(P) == 80, 'pattern length')
stack = ['01']
nodes = certified = dead = depth = 0
while stack:
    w = stack.pop()
    nodes += 1
    depth = max(depth, len(w))
    count = 0
    for i in range(7, len(w)):
        c = next(x for x in '012' if x not in w[i - 1:i + 1])
        if square(w[:i] + c + w[i:]) is None:
            count += 1
        if 45 * count + 6 * possible(w[i:]) <= 11 * (i - 6) + 6 * (w[6:86] in patterns):
            certified += 1
            break
    else:
        need(len(w) < 169, 'every word of length 169 is certified')
        children = [w + c for c in '012' if not square(w + c)]
        dead += not children
        stack.extend(children)
print('prefix search: nodes %d, certified %d, no child %d, maximum word length %d' % (nodes, certified, dead, depth))
need((nodes, certified, dead, depth) == (5318, 1333, 38, 169), 'the numbers stated in the paper')
