"""Exhaust the product of online marking and a freely rearranging opponent.
Offline states are bit masks. A load can keep a fitting set with p, evicting at most one.
"""
from collections import deque
from itertools import combinations, product


def test(n, k, sizes):
    types = [i for i, count in enumerate(sizes) for _ in range(count)]
    pages = range(len(types))
    tag = [i for i, count in enumerate(k) for _ in range(count)] + [-1]*n
    eligible = sorted((i for i in range(len(k)) if sizes[i] > k[i]),
                      key=k.__getitem__, reverse=True)[:n+1]
    L = n + sum(k[i] for i in eligible)
    # Verify the lower construction by actual injections into physical slots.
    pool = [p for p in pages if types[p] in eligible]
    chosen = next(g for g in combinations(pool, L+1)
                  if all(sum(types[p] == i for p in g) > k[i] for i in eligible))

    def fits(g, free):
        if not g:
            return True
        return any(fits(g[1:], free - {j}) for j in free
                   if tag[j] in (-1, types[g[0]]))

    def legal(g):
        return fits(g, set(range(len(tag))))

    assert not legal(chosen)
    assert all(legal(chosen[:j]+chosen[j+1:]) for j in range(L+1))
    masks = [m for m in range(1 << len(types))
             if legal([p for p in pages if m >> p & 1])]
    # Every fixed-slot transition is also available to this opponent.
    choices = {}
    for m, p in product(masks, pages):
        b = 1 << p
        choices[m, p] = [m]
        if not m & b:
            choices[m, p] += [s for s in masks if s & b and s & ~(m | b) == 0 and (m & ~s).bit_count() <= 1]

    def step(c, marks, p):
        if p in c:
            return c, marks, 0
        for j, t in enumerate(tag):
            if t in (types[p], -1) and not (marks >> j & 1):
                return c[:j]+(p,)+c[j+1:], marks | 1 << j, 0
        erase = {types[x] for x in c[-n:]} | {types[p]}
        keep = sum(1 << j for j, x in enumerate(c)
                   if x >= 0 and types[x] not in erase)
        assert (marks & ~keep).bit_count() <= L
        return c, marks & keep, 1

    initial = ((-1,)*len(tag), 0, 0)
    seen = {initial}
    todo = deque([initial])
    edges = 0
    while todo:
        c, marks, m = todo.popleft()
        before = sum(1 << x for j, x in enumerate(c) if marks >> j & 1)
        for p in pages:
            d, flags, reset = step(c, marks, p)
            after = sum(1 << x for j, x in enumerate(d) if flags >> j & 1)
            for s in choices[m, p]:
                # One lost marked page pays one unit of credit.
                assert reset + (after & ~s).bit_count() <= (
                    (before & ~m).bit_count() + (1 - (m >> p & 1)))
                edges += 1
                state = d, flags, s
                if state not in seen:
                    todo.append(state)
                    seen.add(state)
    print('PASS bypass', n, k, sizes, 'states', len(seen), 'edges', edges)


if __name__ == '__main__':
    test(1, (1, 1), (2, 2))
    test(1, (2, 1), (3, 2))
    test(1, (1, 1, 1), (2, 2, 2))
    test(1, (1, 1, 2), (2, 2, 1))
    test(2, (1, 1), (3, 2))
    test(2, (1, 1, 1), (2, 2, 2))
    test(2, (2, 1), (3, 3))
