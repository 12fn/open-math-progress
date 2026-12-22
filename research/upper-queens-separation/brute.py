"""Exact max-min search. Run with Python 3.10+."""
from collections import Counter
from itertools import combinations
from sys import argv


def placements(n, m):
    # Enumerate one column subset per row. For the first remaining row
    # we know which columns the previous row excludes.
    w = (n + 1) // 2
    rows = [tuple(t for t in combinations(range(n), size)
                  if all(b - a > 1 for a, b in zip(t, t[1:])))
            for size in range(w + 1)]

    def visit(r, prev, left, chosen):
        if not left:
            yield chosen
            return
        if left > ((n - r + 1) // 2) * w:
            return
        low = max(0, left - (n - r) // 2 * w)
        for size in range(low, min(w - len(prev), left) + 1):
            for row in rows[size]:
                if all(abs(a-b) > 1 for a in row for b in prev):
                    yield from visit(r+1, row, left-size,
                                     chosen + tuple((r, c) for c in row))

    yield from visit(0, (), m, ())


def gaps(n, queens):
    # All aligned pairs, including pairs behind other queens.
    occupied = set(queens)
    for (a,b), (c,d) in combinations(queens, 2):
        x, y = c-a, d-b
        length = max(abs(x), abs(y))
        assert length > 1
        if x and y and abs(x) != abs(y):
            continue
        mask = 0
        for i in range(1, length):
            p = a + i*(x//length), b + i*(y//length)
            if p in occupied:
                break   # the intervening queen already stops these two
            mask |= 1 << (n*p[0]+p[1])
        else:
            yield mask


def min_pawns(lines, threshold=0):
    fixed = 0
    other = []
    for g in lines:
        if g.bit_count() == 1:
            fixed |= g
        else:
            other.append(g)

    def solve(todo):
        if not todo:
            return 0
        choices = min(todo, key=int.bit_count)
        best = len(todo)
        while choices:
            bit = choices & -choices
            choices -= bit
            best = min(best, 1 + solve([g for g in todo if not g & bit]))
        return best

    other = [g for g in other if not fixed & g]
    if fixed.bit_count() + len(other) < threshold:
        return None
    return fixed.bit_count() + solve(other)


def check(n, m):
    counts = Counter()
    high = -1
    k = (n+1)//2
    verify = n % 2 and k >= 3 and 0 <= k*k-m <= 2
    if verify:
        grid = {(i, j) for i in range(0,n,2) for j in range(0,n,2)}
    for q in placements(n, m):
        cost = min_pawns(gaps(n, q), high)
        if verify:
            missing = grid.difference(q)
            predicted = (len(missing) == k*k-m and
                         all(i in (0,n-1) or j in (0,n-1) for i,j in missing) and
                         all(abs(i-a)+abs(j-b) != 2
                             for (i,j),(a,b) in combinations(missing,2)))
            # Compare after optimization. No prediction is used to prune.
            if cost is not None:
                assert cost <= n*n-k*k-2*(k*k-m)
            assert predicted == (cost == n*n-k*k-2*(k*k-m))
        counts[cost] += 1
        if cost is not None and cost > high:
            high, example = cost, q
    board = '/'.join(''.join('Q' if (r,c) in example else '.' for c in range(n))
                     for r in range(n))
    print(n, m, sum(counts.values()), high, counts[high], board, flush=True)


if __name__ == '__main__':
    print('n m legal maximum maximizers example')
    for item in argv[1:]:
        n, *ds = map(int, item.split(','))
        for d in ds or (0, 1, 2):
            m = ((n+1)//2)**2 - d
            if m >= 0:
                check(n, m)
