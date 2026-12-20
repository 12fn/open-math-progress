"""Standalone direct enumeration for certificates/counts.json. Python 3, standard library.

The input contains no graphs. Reconstruct all coefficients without series inversion.
"""
import json
import sys
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import factorial
from pathlib import Path


@lru_cache(None)
def trees(full, groups, action, stem):
    """Count permitted unordered trees fixed under renaming their leaf colors.

    groups gives disjoint sets of color indices. No clade under an edge may
    contain exactly all the occurrences of a nonempty union of these groups.
    """
    bad = set()
    for bits in product((0, 1), repeat=len(groups)):
        clade = [0]*len(full)
        for take, indices in zip(bits, groups):
            if take:
                for j in indices:
                    clade[j] = full[j]
        bad.add(tuple(clade))

    @lru_cache(None)
    def rec(m, p):
        if (stem or m != full) and m in bad:
            return 0
        if sum(m) == 1:
            return 1
        squared = tuple(p[i] for i in p)
        twice = 0
        for left in product(*(range(v+1) for v in m)):
            if left == m or not any(left):
                continue
            right = tuple(v-x for v, x in zip(m, left))
            image = tuple(left[i] for i in p)  # inverse action
            if image == left:
                twice += rec(left, p) * rec(right, p)
            if image == right:
                twice += rec(left, squared)
        if twice % 2:
            raise ArithmeticError('unordered pair')
        return twice // 2

    return rec(full, action)


def components(i, neighbors):
    """Component numbers after deleting i, in the undirected dependency graph."""
    labels = [-1]*len(neighbors)
    labels[i] = -2
    for v in range(len(labels)):
        if labels[v] != -1:
            continue
        labels[v] = v
        todo = [v]
        while todo:
            for w in neighbors[todo.pop()]:
                if labels[w] == -1:
                    todo.append(w)
                    labels[w] = v
    return labels


def local(i, period, perm, kids, neighbors):
    # A stem with just one token cannot be a bridge. Its target has a
    # second parent reached from 0 along a path avoiding i.
    if len(kids) < 2:
        return 1
    parts = components(i, neighbors)
    names = sorted(set(kids))
    counts = tuple(kids.count(v) for v in names)
    blocks = {}
    step = []
    for j, v in enumerate(names):
        if parts[v] != parts[0]:
            blocks.setdefault(parts[v], []).append(j)
        for _ in range(period):
            v = perm[v]
        step.append(names.index(v))
    # Rename local colors so that cycles of the same length line up in
    # the memoization keys. No quotient or weight change here.
    order = []
    for first, length in sorted(cycles(step), key=lambda c: (c[1], counts[c[0]])):
        j = first
        for _ in range(length):
            order.append(j)
            j = step[j]
    groups = tuple(sorted(tuple(sorted(order.index(j) for j in block))
                          for block in blocks.values()))
    action = tuple(order.index(step[j]) for j in order)
    return trees(tuple(counts[j] for j in order), groups, action, i != 0)


def cycles(perm):
    left = set(range(len(perm)))
    while left:
        i = min(left)
        j, length = i, 0
        while j in left:
            left.remove(j)
            j = perm[j]
            length += 1
        yield i, length


def kind(perm):
    return ','.join(map(str, sorted(d for i, d in cycles(perm) if i)))


def layers(n, start=1):
    if n == 0:
        yield ()
    for size in range(1, n+1):
        for tail in layers(n-size, start+size):
            yield (range(start, start+size),) + tail


def level(n):
    # Group size for each cycle type by direct enumeration.
    sizes = {}
    for perm in permutations(range(1, n+1)):
        key = kind((0,) + perm)
        sizes[key] = sizes.get(key, 0) + 1
    sums = {k: [0]*n for k in sizes}
    for layout in layers(n):
        choices = []
        previous = 0
        for layer in layout:
            pairs = [(v, w) for v, w in combinations_with_replacement(range(layer.start), 2)
                     if w >= previous]
            choices.extend([pairs]*len(layer))
            previous = layer.start
        group = [(0,) + sum(blocks, ()) for blocks in product(*map(permutations, layout))]
        weight = factorial(n) // len(group)
        for inputs in product(*choices):
            parents = ((),) + inputs
            children = [[] for _ in parents]
            for v, pair in enumerate(parents):
                for w in pair:
                    children[w].append(v)
            sinks = children.count([]) - 1  # zero-based column
            neighbors = [row + list(pair) for row, pair in zip(children, parents)]
            for p in group:
                for v, (a, b) in enumerate(inputs, 1):
                    x, y = p[a], p[b]
                    if parents[p[v]] != ((x, y) if x <= y else (y, x)):
                        break
                else:
                    ways = weight
                    for i, d in cycles(p):
                        ways *= local(i, d, p, children[i], neighbors)
                        if not ways:
                            break
                    if ways:
                        sums[kind(p)][sinks] += ways
    counts = [sum(column) for column in zip(*sums.values())]

    def exact(v, m):
        q, r = divmod(v, m)
        if r:
            raise ArithmeticError('orbit division')
        return q

    fixed = {k: [exact(v, sizes[k]) for v in row] for k, row in sums.items()}
    histogram = [exact(v, factorial(n)) for v in counts]
    return dict(level=n, fixed=fixed, sinks=histogram, total=sum(histogram))


def unique(pairs):
    d = dict(pairs)
    if len(d) != len(pairs):
        raise ValueError('duplicate key')
    return d


def validate(data, expected):
    # Comparing canonical JSON also distinguishes booleans and floats from integers.
    if json.dumps(data, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError('certificate mismatch')


def recompute():
    result = []
    for n in range(1, 8):
        row = level(n)
        print(n, row['total'], row['sinks'], flush=True)
        result.append(row)
    return result


def read(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=unique)


if __name__ == '__main__':
    given = read(sys.argv[1] if len(sys.argv) > 1 else 'certificates/counts.json')
    validate(given, recompute())
    print('ACCEPT')
