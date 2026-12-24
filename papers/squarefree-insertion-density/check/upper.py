"""Second program for the upper bound (Proposition 7): windows of 200 letters, squares found by a regular expression.

Every legality test here is by definition: insert the letter and search the whole word for a square.
The program shares no code with upper.cpp. It takes about six minutes."""
import re
import sys
from functools import lru_cache

W, R = 200, 100
square = re.compile(r'(.+)\1').search
NAMES = '012'


def need(ok, what):
    if not ok:
        print('FAILED:', what)
        sys.exit(1)


@lru_cache(maxsize=2_000_000)
def weight(w, g):
    c = next(c for c in NAMES if c != w[g - 1] and c != w[g])
    return 34 if square(w[:g] + c + w[g:]) is None else -11


@lru_cache(maxsize=2_000_000)
def children(w):
    return [w + c for c in NAMES if square(w + c) is None]


def normal(w):
    seen = ''.join(dict.fromkeys(w))
    return w.translate(str.maketrans(seen, NAMES[:len(seen)]))


def total(w, first, start):
    """start + the weights of the gaps first, first+1, ... of w, or None if some partial sum is not positive"""
    for g in range(first, len(w)):
        start += weight(w, g)
        if start <= 0:
            return None
    return start


largest, good, level = 0, 0, ['01']
for n in range(2, W + 1):
    level = [(w, total(w, 1, 0)) for w in level]
    level = [(w, t) for w, t in level if t is not None]
    good += len(level)
    largest = max([largest] + [t for w, t in level])
    if n < W:
        level = [u for w, t in level for u in children(w)]
phi = {w: sum(weight(w, g) for g in range(1, R)) for w, t in level}
print('good words of length 2 to %d: %d, of length %d: %d, largest weight %d' % (W, good, W, len(phi), largest), flush=True)

changed = set(phi)
while changed:                      # rounds: use every state whose bound was raised in the last round
    again = set()
    for y in sorted(changed):
        for u in children(y):
            s = phi[y] + weight(u, R)
            z = normal(u[1:])
            if s <= 0 or phi.get(z, 0) >= s:
                continue
            t = total(z, R, s)
            if t is None:
                continue
            need(s < 900, 'the bounds stay finite')
            largest = max(largest, t)
            phi[z] = s
            again.add(z)
    changed = again
print('states %d, K = %d' % (len(phi), largest))
need((good, len(phi), largest) == (21829, 16053, 166), 'the numbers stated in the paper')
