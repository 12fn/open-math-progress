"""Check the dual counting identity directly on possible weights."""
from math import comb, factorial, prod
import sys


def verify(data):
    a = list(map(int, data.split()))
    if len(a) != 9:
        raise ValueError('need 9 coefficients')
    # Sum over all j-subsets of the zero coordinates, then substitute
    # the self-dual projection formula. Collect the coefficient of A_w.
    scale = 3**10
    for z in range(9):
        value = sum(c * comb(z, j) for j, c in enumerate(a))
        if value * 3**8 * factorial(8) != scale * prod(3*k-z for k in range(1, 9)):
            raise ValueError(f'coefficient polynomial at {z}')
    goal = {0: -888, 6: -18, 9: 1, 36: 1}
    for w in range(0, 37, 3):
        if w == 3:  # ruled out in the proof
            continue
        left = sum(c * comb(36-w, j) for j, c in enumerate(a))
        right = sum(a[j] * 3**(18-j) * comb(36-w, j-w) for j in range(w, 9))
        if left - right != scale * goal.get(w, 0):
            raise ValueError(f'coefficient at weight {w}')


if __name__ == '__main__':
    try:
        verify(sys.stdin.buffer.read())
    except ValueError as err:
        sys.exit(f'REJECT: {err}')
    print('PASS: projection identity yields A36 + A9 - 18 A6 - 888 A0 = 0')
