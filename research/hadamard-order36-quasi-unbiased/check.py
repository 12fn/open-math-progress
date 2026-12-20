"""Standalone exact checker. Input on stdin, no search dependencies."""
import sys
from itertools import combinations


def require(ok, message):
    if not ok:
        raise ValueError(message)


def gram(A, B, value, label):
    for i, row in enumerate(A):
        for j, other in enumerate(B):
            dot = sum(x*y for x, y in zip(row, other))
            require(dot == (value if i == j else 0), f'{label} at {i},{j}: {dot}')


def check(data):
    rows = data.split(b'\n')
    if rows and rows[-1] == b'':
        rows.pop()
    require(len(rows) == 8*36, 'wrong row count')
    family = []
    sign = {ord('+'): 1, ord('-'): -1}
    for k in range(8):
        A = []
        for line in rows[k*36:(k+1)*36]:
            require(len(line) == 36 and set(line) <= sign.keys(), 'bad sign row')
            A.append([sign[c] for c in line])
        gram(A, A, 36, f'Hadamard {k}')
        family.append(A)
    for i, j in combinations(range(8), 2):
        W = []
        for x in family[i]:
            line = []
            for y in family[j]:
                t = sum(a*b for a, b in zip(x, y))
                require(t in (-12, 0, 12), f'cross {i},{j}: {t}')
                line.append(t // 12)
            W.append(line)
        for B in (W, list(zip(*W))):
            require(all(sum(abs(z) for z in r) == 9 for r in B), 'weight')
            gram(B, B, 9, f'weighing {i},{j}')
    # Also verify the compact description in proof.md against the supplied rows.
    maps = [(1, 0), (16, 12), (9, 16), (9, 1), (4, 7), (4, 5), (2, 13), (1, 8)]
    for A, (a, b) in zip(family, maps):
        for r, original in zip(A, family[0]):
            for start in (0, 18):
                require(r[start] == original[start], 'infinity')
                for t in range(17):
                    preimage = (t-b)*pow(a, -1, 17) % 17
                    require(r[start+1+t] == original[start+1+preimage], 'affine formula')


if __name__ == '__main__':
    try:
        check(sys.stdin.buffer.read())
    except ValueError as err:
        sys.exit(f'REJECT: {err}')
    print('PASS: 8 Hadamards of order 36, all 28 pairs, W and transpose have Gram 9I')
