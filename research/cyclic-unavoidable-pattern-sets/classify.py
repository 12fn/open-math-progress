"""Generate all minimum sets for widths four and five. Python 3.10+."""
from itertools import permutations
from collections import Counter
from pathlib import Path


def orders(letters):
    return map(''.join, permutations(letters))


def standard(w):
    return ''.join(str(sorted(w).index(x)+1) for x in w)


def windows(k, n):
    # Root the host at 1. Report a pattern once even if it occurs twice.
    for tail in orders('2345678'[:n-1]):
        double = ('1' + tail) * 2
        yield {standard(double[i:i+k]) for i in range(n)}


def candidates(k, words):
    # Each row needs at least one hit. The first rows need exactly one.
    groups = [set(words[i:i+k]) for i in range(0, len(words), k)]
    sets = groups + list(windows(k, k+1))
    rows = [sum(1 << words.index(w) for w in s) for s in sets]
    cover = [sum(1 << r for r, s in enumerate(sets) if w in s) for w in words]

    def visit(left, free, path):
        if left == 0:
            yield tuple(sorted(path))
            return
        scan = left
        best = k+2
        while scan:
            bit = scan & -scan
            scan -= bit
            options = rows[bit.bit_length()-1] & free
            size = options.bit_count()
            if size == 0:
                return
            if size < best:
                choices, best = options, size
                if best == 1:
                    break
        while choices:
            bit = choices & -choices
            choices -= bit
            free -= bit  # later branches exclude this choice too
            j = bit.bit_length()-1
            yield from visit(left & ~cover[j], free & ~rows[j//k], path + [j])

    yield from visit((1 << len(rows))-1, (1 << len(words))-1, [])


def filter_hosts(k, n, words, paths):
    masks = [0]*len(words)
    host_count = 0
    for s in windows(k, n):
        for w in s:
            masks[words.index(w)] |= 1 << host_count
        host_count += 1
    full = (1 << host_count)-1
    for p in paths:
        hits = 0
        for j in p:
            hits |= masks[j]
        if hits == full:
            yield p


def orbit(p, words):
    def index(w):
        return words.index(w)
    def complement(w):
        return ''.join(str(len(w)+1-int(c)) for c in w)
    f = [words[j] for j in p]
    return {tuple(sorted(index(w) for w in g))
            for h in (f, list(map(complement, f)))
            for g in (h, [w[::-1] for w in h])}


def monotone(edges, vertices, d, sign):
    """Zero-based ranks measured from below (+1) or from above (-1)."""
    r = dict.fromkeys(vertices, 0)
    while True:
        changed = False
        for x, y, w in edges:
            order = sorted(w[:-1], reverse=sign < 0)
            letter = order[r[x]]
            need = sum((v < letter if sign > 0 else v > letter) for v in w[1:])
            if need == d:
                return None
            if need > r[y]:
                changed = True
                r[y] = need
        if not changed:
            return {v: (r[v]+1 if sign > 0 else d-r[v]) for v in vertices}


def certificate(p, graph, vertices, k):
    edges = [e for j, e in enumerate(graph) if j not in p]
    reach = {v: {v} for v in vertices}
    for x, y, w in edges:
        reach[x].add(y)
    for z in vertices:
        for x in vertices:
            if z in reach[x]:
                reach[x] |= reach[z]
    marks = {}
    sizes = []
    for v in vertices:
        if v in marks:
            continue
        block = {u for u in reach[v] if v in reach[u]}
        internal = [(x, y, w) for x, y, w in edges if x in block and y in block]
        sizes.append(len(block))
        for sign in (1, -1):
            r = monotone(internal, block, k-1, sign)
            if r:
                # Verify each inequality directly on the original letters.
                for x, y, w in internal:
                    a = int(w[x.index(str(r[x]))])
                    b = int(w[1+y.index(str(r[y]))])
                    assert sign*(b-a) >= 0
                for x in block:
                    marks[x] = (('+' if sign > 0 else '-') + str(r[x])) if internal else '..'
                break
        else:
            raise AssertionError(p)
    return ''.join(marks[v] for v in vertices), tuple(sorted(sizes, reverse=True))


def main(k):
    words = [w[i:]+w[:i] for tail in orders('2345'[:k-1])
             for w in ['1'+tail] for i in range(k)]
    graph = [(standard(w[:-1]), standard(w[1:]), w) for w in words]
    vertices = list(orders('1234'[:k-1]))
    paths = list(candidates(k, words))
    print('k', k, 'through', k+1, len(paths))
    if k == 5:
        for n in (7, 8):
            paths = list(filter_hosts(k, n, words, paths))
            print('through', n, len(paths))
    assert len(set(paths)) == len(paths)
    todo = set(paths)
    orbit_sizes, types = Counter(), Counter()
    lines = []
    for p in sorted(paths):
        if p not in todo:
            continue
        assert [i//k for i in p] == list(range(len(vertices)))
        group = orbit(p, words)
        assert group <= todo
        todo -= group
        cert, sizes = certificate(p, graph, vertices, k)
        orbit_sizes[len(group)] += 1
        types[sizes] += len(group)
        code = ''.join(str(j % k) for j in p)
        lines.append(f'{code} {len(group)} {cert}\n')
    assert not todo
    print('orbit count', len(lines), 'by size', sorted(orbit_sizes.items()))
    if k == 4:
        print('by component sizes', sorted(types.items()))
        pairs = Counter((p[0] % k, p[-1] % k) for p in paths)
        print('first and last digits')
        for i in range(k):
            print([pairs[i,j] for j in range(k)])
        print(''.join(lines), end='')
    Path(__file__).with_name(f'classes{k}.txt').write_text(''.join(lines))


if __name__ == '__main__':
    main(4)
    main(5)
