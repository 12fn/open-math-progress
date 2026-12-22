#!/usr/bin/env python3
"""Independent slow checks. Standard Python only, no compiled search imports."""
import argparse
from collections import Counter
from itertools import combinations, permutations
from math import factorial, comb
from time import perf_counter

ABC = '0123456789A'
LIMIT = {4: 0, 5: 1, 6: 4, 7: 10, 8: 21, 9: 38, 10: 63, 11: 99}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def rotate(s):
    i = s.index(min(s))
    return s[i:] + s[:i]


def systems(path, n):
    with open(path) as f:
        for num, line in enumerate(f, 1):
            rows = tuple(line.split())
            require(len(rows) == n, (path, num, 'wrong number of rows'))
            for v, row in zip(ABC, rows):
                require(''.join(sorted(row)) == ABC[:n].replace(v, ''), (path, num, row))
            yield rows


def templates(n):
    for a, b, c, d in combinations(ABC[:n], 4):
        yield a+b+c+d, (b+c+d, a+d+c, a+b+d, a+c+b)


def recount(rows):
    # Restrict each row literally to the other three vertices. Test the two templates.
    bad = 0
    for q, positive in templates(len(rows)):
        induced = tuple(rotate(''.join(ch for ch in rows[ABC.index(v)] if ch in q)) for v in q)
        if induced != positive and induced != tuple(s[0]+s[2]+s[1] for s in positive):
            bad += 1
    return bad


def normalize(rows):
    # Try every origin with each cyclic shift and each direction. Strings use 0,1,...,A.
    names = ABC[:len(rows)]
    result = None
    for v, ring in zip(names, rows):
        for sense in (1, -1):
            oriented = dict(zip(names, (s[::sense] for s in rows)))
            for i in range(len(ring)):
                shifted = ring[i:] + ring[:i]
                order = v + shifted[::sense]
                trans = str.maketrans(order, names)
                # Root row always increasing, every later row begins at the root.
                other = []
                for ch in order[1:]:
                    row = oriented[ch].translate(trans)
                    at = row.index('0')
                    r = row[at:] + row[:at]
                    if not other and result and r > result[1]:
                        break
                    other.append(r)
                else:
                    value = (names[1:], *other)
                    if result is None or value < result:
                        result = value
    return result


def choices(v, n):
    s = ABC[:n].replace(v, '')
    return [s[0]+''.join(p) for p in permutations(s[1:])]


def burnside(n):
    names = ABC[:n]
    orders = {v: choices(v, n) for v in names}
    sums = [0, 0]
    for perm in permutations(names):
        rename = dict(zip(names, perm))
        seen = set()
        fixed = [1, 1]
        for v in names:
            if v in seen:
                continue
            power = list(names)
            length = 0
            w = v
            while w not in seen:
                seen.add(w)
                w = rename[w]
                power = [rename[x] for x in power]
                length += 1
            mapping = str.maketrans(names, ''.join(power))
            for rev in [0, 1]:
                direction = (-1)**(rev*length)
                fixed[rev] *= sum(rotate(s.translate(mapping)[::direction]) == s for s in orders[v])
        for i in [0, 1]:
            sums[i] += fixed[i]
    count, remainder = divmod(sum(sums), 2*factorial(n))
    require(remainder == 0, 'Burnside divisibility')
    print('Burnside', n, 'sum(ordinary, reversed)', sums, 'classes', count)
    return count


def product_test(n, prefix):
    # No gluing. Choose a full cyclic permutation for each vertex.
    # Mark each four-set where some assigned row agrees with the stated template,
    # and likewise for the reversed template. A conflict is irreversible.
    names = ABC[:n]
    quads = list(templates(n))
    def options(v):
        for s in choices(v, n):
            agree = oppose = 0
            for i, (q, positive) in enumerate(quads):
                if v in q:
                    want = positive[q.index(v)]
                    got = rotate(''.join(x for x in s if x in q))
                    if got == want:
                        agree |= 1 << i
                    else:
                        require(got == want[0]+want[2]+want[1], 'triple')
                        oppose |= 1 << i
            yield s, agree, oppose
    menus = [list(options(v)) for v in names]
    s, agree, oppose = menus[0][0]
    bound = comb(n,4) if n <= 6 else LIMIT[n]
    tests = [0]*n
    visited = Counter()
    survivors = set()
    rows = [s] * n
    def visit(i, a, b):
        tests[i] += len(menus[i])
        for row, pos, neg in menus[i]:
            x = a | pos
            y = b | neg
            cost = (x & y).bit_count()
            if cost > bound:
                continue
            rows[i] = row
            if i+1 < n:
                visit(i+1, x, y)
            else:
                visited[cost] += 1
                if cost <= LIMIT[n]:
                    require(cost == recount(rows), 'product mask')
                    survivors.add(normalize(rows))
    if n <= 7:
        visit(1, agree, oppose)
    else:
        # Root at a vertex in at most floor(4*bound/n) bad four-sets.
        # Among neighbors, choose 1 to maximize direct conflict with row 0.
        rootcap = 4*bound//n
        star = agree | oppose
        rated = [sorted((((pos & oppose) | (neg & agree)).bit_count(), r, pos, neg)
                        for r, pos, neg in menu) for menu in menus]
        def anchored(i, a, b, maximum):
            for weight, row, pos, neg in rated[i]:
                if weight > maximum:
                    break
                tests[i] += 1
                x = a | pos
                y = b | neg
                bad = x & y
                if (bad & star).bit_count() > rootcap or bad.bit_count() > bound:
                    continue
                rows[i] = row
                if i+1 < n:
                    anchored(i+1, x, y, weight if i == 1 else maximum)
                else:
                    visited[bad.bit_count()] += 1
                    require(bad.bit_count() == recount(rows), 'anchored mask')
                    survivors.add(normalize(rows))
        anchored(1, agree, oppose, rootcap)
    if n <= 6:
        require(sum(visited.values()) == factorial(n-2)**(n-1), 'product size')
    expected = set(systems(f'{prefix}{n}.txt', n))
    print('row product', n, 'bound', bound, 'row trials', tests, 'complete histogram', dict(sorted(visited.items())))
    require(survivors == expected, (n, len(survivors), len(expected), 'different pruned sets'))
    print('exact class match', n, len(survivors))


def check_file(n, path, bound, burn=False):
    start = perf_counter()
    hist = Counter()
    previous = None
    for i, rows in enumerate(systems(path, n), 1):
        require(previous is None or previous < rows, (path, i, 'duplicate or out of order'))
        require(normalize(rows) == rows, (path, i, 'normal form'))
        cost = recount(rows)
        require(cost <= bound, (path, i, 'out of range', cost))
        hist[cost] += 1
        previous = rows
    if burn:
        require(sum(hist.values()) == burnside(n), (path, 'orbit total'))
    print('recount', path, sum(hist.values()), dict(sorted(hist.items())), 'seconds', round(perf_counter()-start, 3))
    return hist


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('test', choices=['product', 'burnside', 'tables','all','witness'])
    ap.add_argument('orders', type=int, nargs='+')
    ap.add_argument('--prefix')
    args = ap.parse_args()
    for n in args.orders:
        if args.test == 'burnside':
            burnside(n)
        elif args.test == 'product':
            product_test(n, args.prefix or 'data/n')
        elif args.test == 'witness':
            for x in systems(args.prefix, n):
                print('score', recount(x), ' '.join(x))
        else:
            full = args.test == 'all'
            path = (args.prefix or ('data/all' if full else 'data/n')) + str(n) + '.txt'
            check_file(n, path, comb(n, 4) if full else LIMIT[n], full)
