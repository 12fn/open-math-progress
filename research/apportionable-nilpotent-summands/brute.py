"""Independent finite search in orders 2,3. No imports from verify.py."""
from collections import Counter
from itertools import product, permutations

# Store (a + b*sqrt(-3))/2. No floats or approximate comparisons.
Z, U = (0, 0), (2, 0)
roots = [U, (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]


def plus(*xs):
    return sum(x for x, _ in xs), sum(y for _, y in xs)


def minus(x, y):
    return x[0]-y[0], x[1]-y[1]


def times(x, y):
    a, b = x
    c, d = y
    e, f = a*c-3*b*d, a*d+b*c
    assert e % 2 == f % 2 == 0
    return e//2, f//2


def det(M):
    ans = Z
    for p in permutations(range(len(M))):
        val = U
        for i, j in enumerate(p):
            val = times(val, M[i][j])
        sign = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        ans = minus(ans, val) if sign % 2 else plus(ans, val)
    return ans


def mm(A, B):
    return tuple(tuple(plus(*(times(x, y) for x, y in zip(r, c)))
                       for c in zip(*B)) for r in A)


def similarity_witness(H, J):
    # Try small columns independently of the construction. Each target J
    # is upper triangular with Jordan blocks of eigenvalue 0 or 1.
    n = len(H)
    cols = {}
    pool = list(product([Z]+roots, repeat=n))
    pool.extend(zip(*mm(H, H)))
    for c in dict.fromkeys(pool):
        if all(x == Z for x in c):
            continue
        image = tuple(row[0] for row in mm(H, tuple((x,) for x in c)))
        for eig in [Z, U]:
            residual = tuple(minus(x, times(eig, y)) for x, y in zip(image, c))
            cols.setdefault((eig, residual), []).append(c)

    def extend(chosen):
        k = len(chosen)
        if k == n:
            S = tuple(zip(*chosen))
            if det(S) != Z:
                assert mm(H, S) == mm(S, J)
                return S
            return None
        rhs = chosen[-1] if k and J[k-1][k] == U else (Z,)*n
        for c in cols.get((J[k][k], rhs), []):
            S = extend(chosen+[c])
            if S:
                return S
    return extend([])


def targets(n):
    # (number of ones on diagonal, zero Jordan block lengths)
    for ones in (0, 1):
        k = n-ones
        for blocks in ([(1,)] if k == 1 else [(2,), (1, 1)] if k == 2
                       else [(3,), (2, 1)]):
            if not ones and max(blocks) == 1:
                continue  # the all-zero matrix has modulus 0
            T = [[Z]*n for _ in range(n)]
            if ones:
                T[0][0] = U
            start = ones
            for size in blocks:
                for i in range(start, start+size-1):
                    T[i][i+1] = U
                start += size
            yield (ones, blocks), T


def main():
    assert __debug__
    assert all(a*a+3*b*b == 4 for a, b in roots)
    for n in (2, 3):
        goal = dict(targets(n))
        counts = Counter()
        witnesses = {}
        total = 0
        # Any sixth-root matrix can be diagonal-conjugated to have first
        # row equal to 1 off the diagonal. Enumerate the remaining entries.
        for diag in product(roots, repeat=n):
            tr = plus(*diag)
            total += 6**((n-1)**2)
            if tr not in (Z, U):
                continue
            for stuff in product(roots, repeat=(n-1)**2):
                it = iter(stuff)
                H = tuple(tuple(diag[i] if i == j else U if i == 0 else next(it)
                                for j in range(n)) for i in range(n))
                if n == 3:
                    e2 = plus(*(minus(times(diag[i], diag[j]), times(H[i][j], H[j][i]))
                                for i, j in ((0, 1), (0, 2), (1, 2))))
                    if e2 != Z:
                        continue
                if det(H) != Z:
                    continue
                # charpoly now X^n or (X-1)X^(n-1). Decide block sizes
                # by direct multiplication. All candidates are nonzero.
                square = mm(H, H)
                if tr == Z:
                    blocks = (2,) if n == 2 else ((2, 1) if all(
                        x == Z for row in square for x in row) else (3,))
                else:
                    blocks = (1,)*(n-1) if square == H else (2,)
                key = (int(tr == U), blocks)
                counts[key] += 1
                if key not in witnesses:
                    S = similarity_witness(H, goal[key])
                    if S:
                        witnesses[key] = H, S
        assert total == 6**(n*n-n+1) and set(witnesses) == set(counts) == set(goal)
        print('Order', n, 'normalized search space', total)
        for key in goal:
            H, S = witnesses[key]
            assert det(S) != Z and mm(H, S) == mm(S, goal[key])
            print('ones, zero blocks', key, 'count', counts[key], 'verified HS=SJ')
            print('H =', H)
            print('S =', S)


if __name__ == '__main__':
    main()
