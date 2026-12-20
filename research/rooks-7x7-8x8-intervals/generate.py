#!/usr/bin/env python3
"""Arithmetic search and certificate generator. Write to standard output."""
from itertools import product


def reason(n, b, u, v):
    # u and v are the numbers of used rows and columns.
    r, c = n-u, n-v
    t = r*c
    k = n*n - (b+1)*t
    if (n, b) == (8, 2) and k >= 16:
        return 'K'
    if k < u or k < v:
        return 'L'
    if k > u*v:
        return 'U'
    mixed = u*c + v*r
    if not t <= mixed <= min(b, 2)*t:
        return 'M'
    # At least 2u-k used rows are singletons, and likewise for columns.
    if c*max(0, 2*u-k) + r*max(0, 2*v-k) > t:
        return 'X'
    # In a full rectangle each internal empty line contributes a whole
    # strip of double attacks. Test all possible counts of such lines.
    if k == u*v and b == 2:
        if all(u*x + v*y != t for x, y in product(range(c+1), range(r+1))):
            return 'X'
    raise RuntimeError(f"arithmetic did not settle {(n,b,r,c,k)}")


for n, b in product((7,8), (1,2,3,4)):
    print(n, b)
    for u in range(n-1, 0, -1):
        print(''.join(reason(n, b, u, v) for v in range(n-1, 0, -1)))
print('board')
# The example credited to GS in the 8 by 8 Rooks table.
for i in range(8):
    print(''.join('R' if i%4 in (1,2) and j%4 in (1,2) else '.' for j in range(8)))
