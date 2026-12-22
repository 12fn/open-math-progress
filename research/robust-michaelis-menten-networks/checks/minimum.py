"""Independent finite proof by evaluating the determinant and adjugate at one integer.
States are indexed from 0. The product vertex has index n.
"""
from itertools import product

X = 65536  # larger than 3^3 * 6^4 for the two-forest numerator


def minor(A, row, col):
    a = [v for i, line in enumerate(A) if i != row
         for j, v in enumerate(line) if j != col]
    if len(a) == 4:
        return a[0]*a[3] - a[1]*a[2]
    return a[0] if a else 1


def degrees(z):
    ans = set()
    i = 0
    while z:
        z, c = divmod(z, X)
        if c:
            ans.add(i)
        i += 1
    return ans


def free_bound(n, start, edges):
    # Any subset containing the start may be the free side.
    for flags in product((False, True), repeat=n):
        if all(flags[i] for i in start) and all(
            (not label and not flags[i]) if j == n else
            (label == (flags[i] and not flags[j]))
            for i, j, label in edges):
            return True
    return False


def run(n):
    vertices = range(n)
    cells = [(i,j) for i in vertices for j in range(n+1) if i != j]
    valid, broken = [0]*n, [0]*n
    parallel = strict = physical = 0
    for rates in product((0, 1, X, X+1), repeat=n*n):
        A = [[0]*n for _ in vertices]
        for (i,j), k in zip(cells, rates):
            A[i][i] += k
            if j < n:
                A[i][j] -= k
        # First row cofactor expansion. Skip networks lacking an exit path.
        det = sum((-1)**j * A[0][j] * minor(A,0,j) for j in vertices)
        if not det:
            continue
        F = [[(-1)**(i+j) * minor(A,j,i) for j in vertices] for i in vertices]
        for s in range(n):
            start = range(s+1)
            U = [sum(F[i][j] for i in start) for j in vertices]
            if min(U) <= 0:  # some vertex cannot be visited
                continue
            valid[s] += 1
            # Check the tree sum before testing the two moment numerators.
            tree = degrees(det)
            if len(tree) != 1:
                continue
            d, = tree
            first = degrees(sum(U))
            if not first <= {d, d-1}:
                continue
            second = degrees(sum(u*sum(row) for u,row in zip(U,F)))
            if second <= {2*d, 2*d-1, 2*d-2}:
                continue
            broken[s] += 1
            strict += len(first) == 2
            parallel += (X+1 in rates)
            edges = [(i,j,label) for (i,j),k in zip(cells,rates)
                     for label in (0,1) if k in (X**label, X+1)]
            physical += free_bound(n, start, edges)
    print(f'n={n}: valid={valid}, failures={broken}, parallel={parallel}, '
          f'both coefficients positive={strict}, free/bound={physical}')
    assert valid == {1:[3], 2:[171,216], 3:[211950,231768,245376]}[n]
    assert broken == ([24,0,0] if n == 3 else [0]*n)
    assert parallel == (12 if n == 3 else 0) and physical == 0 and strict == sum(broken)


if __name__ == '__main__':
    for n in range(1,4):
        run(n)
