"""Second check of the part of extensions.md on deleting a neuron. Standard library only.

Complexes are sets of integers (bit i-1 is neuron i), with the empty face 0 included.
Complexes of dimension at most 2 are decided exactly: a triangle in a free edge can always be
removed first, the order does not matter, and the graph that is left must be a tree.
The one complex of dimension 3 whose collapse is needed, K, is collapsed explicitly."""
from itertools import combinations

FACETS = '135 235 245 124 134 348 128 178 127 237 367 136 156 456 468 678 238'
TETRA = '1279 1289 1789'
WORDS = ('1 2 3 4 5 6 7 8 12 13 14 15 16 19 23 24 25 27 28 34 35 36 37 38 45 46 48 56 67 68 78 '
         '124 129 134 135 136 156 179 189 235 237 238 245 348 367 456 468 678 1279 1289 1789')


def mask(s):
    return sum(1 << int(c) - 1 for c in s)


def size(x):
    return bin(x).count('1')


def close(words):
    out = set()
    for w in words:
        s = w
        while True:
            out.add(s)
            if not s:
                break
            s = (s - 1) & w
    return out


def link(X, s):
    return {t ^ s for t in X if t & s == s}


def cofaces(X, a):
    return [a | 1 << i for i in range(12) if not a >> i & 1 and a | 1 << i in X]


def strip(X, top):
    """Remove free pairs whose larger member has `top` vertices, until none is left."""
    X = set(X)
    again = True
    while again:
        again = False
        for a in sorted(X):
            if size(a) == top - 1 and a and a in X:
                up = cofaces(X, a)
                if len(up) == 1:
                    X -= {a, up[0]}
                    again = True
    return X


def collapsible(X):
    top = max(map(size, X), default=0)
    if top == 0:
        return False                       # no vertex at all
    assert top <= 3, 'only dimension at most 2 is decided here'
    X = strip(X, 3)
    if max(map(size, X)) == 3:
        return False
    vertices = [a for a in X if size(a) == 1]
    edges = [a for a in X if size(a) == 2]
    seen, todo = {vertices[0]}, [vertices[0]]
    while todo:
        v = todo.pop()
        for e in edges:
            if e & v and e ^ v not in seen:
                seen.add(e ^ v)
                todo.append(e ^ v)
    return len(seen) == len(vertices) == len(edges) + 1


def trunks(C, bits, proper):
    n = range(1 if proper else 0, 1 << bits)
    return {frozenset(c for c in C if c & s == s) for s in n} | {frozenset()}


def morphism(C, F, f, bits, proper):
    source, target = trunks(C, bits, proper), trunks(F, bits, proper)
    whole = frozenset(C)
    ok = all(frozenset(c for c in C if f(c) in T) in source for T in target)
    return ok and (not proper or whole not in source)


def reduced(C, neurons, bits):
    for i in neurons:
        v = 1 << i - 1
        t = {c for c in C if c & v}
        assert t
        for s in range(1 << bits):
            if not s & v and {c for c in C if c & s == s} == t:
                return False
    return True


if __name__ == '__main__':
    D = close(map(mask, FACETS.split()))
    K = D | close(map(mask, TETRA.split()))
    nine = mask('9')
    # First remove the three tetrahedra, then decide the 2-dimensional rest exactly.
    after = K
    for pair in ('127/1279', '179/1789', '189/1289'):
        a, b = map(mask, pair.split('/'))
        assert {t for t in after if t & a == a} == {a, b}
        after = after - {a, b}
    assert collapsible(after)
    assert not collapsible(D) and all(len(cofaces(D, a)) >= 2 for a in D if size(a) == 2)
    print('K collapses, D does not and has no free edge')

    needed = {s for s in K if s and not collapsible(link(K, s))}
    given = set(map(mask, WORDS.split()))
    assert needed == given and len(given) == 51 and nine not in given
    print('faces of K whose link does not collapse:', len(needed), '- the printed list')

    drop = lambda w: w & ~nine
    image = {drop(w) for w in given}
    assert image == D - {0} and len(image) == 49
    m = 1 << 9
    for name, C, F, neurons in [
            ('without the empty word', given, image, range(1, 10)),
            ('with the empty word', {0} | {w | m for w in given}, {0} | {w | m for w in image},
             range(1, 11))]:
        gaps = close(C) - C
        for s in gaps:
            L = link(close(C), s)
            if s & m or name.startswith('without'):
                assert L == K or collapsible(L)
            else:                           # a cone with apex the marker
                assert all(t | m in L for t in L)
        assert any(link(close(F), s) == D for s in close(F) - F)
        assert morphism(C, F, drop, 10, False)
        if 0 in C:
            assert morphism(C, F, drop, 10, True)
        assert reduced(C, neurons, 10)
        assert reduced(F, [i for i in neurons if i != 9], 10)
        print(f'{name}: {len(C)} words onto {len(F)}, locally great above, not below, both reduced')
    print('SMALL DELETIONS: PASS')
