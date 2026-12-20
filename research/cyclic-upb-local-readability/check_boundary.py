"""Verify failure of condition (*) in a noncyclic instance by full tensor expansion."""
from fractions import Fraction
import json
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dot(u, v):
    return sum(a*b for a,b in zip(u, v))


def expand(row):
    out = [1]
    for pair in row:
        out = [a*b for a in out for b in pair]
    return out


def verify(file):
    rows = json.loads(file.read_text())
    require(type(rows) is list and len(rows) == 8, 'length')
    for row in rows:
        require(type(row) is list and len(row) == 7, 'column count')
        for v in row:
            require(type(v) is list and len(v) == 2 and
                    all(type(z) is int for z in v) and any(v), 'local vector')
    for r, row in enumerate(rows):
        for s in range(r):
            for k, (v,w) in enumerate(zip(row,rows[s]),1):
                require(v[0]*w[1] != v[1]*w[0], 'repeated ray')
                require((dot(v,w) == 0) == (r ^ s == k), 'wrong factorization')
    states = [expand(row) for row in rows]
    g = [dot(v,v) for v in states]
    require(all(dot(states[r],states[s]) == 0 for r in range(8)
                for s in range(r)), 'global orthogonality')

    # First site acts by J (Pauli Y divided by i), second by Pauli Z.
    # Compute the three unnormalized compressions in dimension 128.
    def first(v):
        return [-z for z in v[64:]] + v[:64]

    def second(v):
        return [-z if k & 32 else z for k,z in enumerate(v)]

    def table(transform):
        cols = [transform(w) for w in states]
        return [[dot(v,w) for w in cols] for v in states]

    L = table(first)
    for R in [table(second), table(lambda w: first(second(w)))]:
        require(any(any(row) for row in L) and any(any(row) for row in R), 'trivial matrix')
        for r in range(8):
            for s in range(8):
                # Outer normalizers cancel. The internal index needs 1/g[k].
                error = sum(Fraction(L[r][k]*R[k][s] - R[r][k]*L[k][s], g[k])
                            for k in range(8))
                require(error == 0, 'nonzero commutator')
    print('Noncyclic K8 verified. Both commutator coefficients vanish.')


if __name__ == '__main__':
    verify(Path(sys.argv[1] if len(sys.argv) > 1 else 'certificates/boundary.json'))
