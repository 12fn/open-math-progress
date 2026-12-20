"""Optional search-side replay of the fixed-seed calculation by symmetry."""
from construct import candidates, squares, image, clique

FULL = (1 << 36) - 1
HALF = (1 << 18) - 1


def affine(v, a, b):
    if a not in squares:
        v ^= (1 << 19) - 2
    return image(v, a, b)


def generators(v):
    # Signed coordinate permutations. Orient images to start with +.
    yield affine(v, 1, 1)
    yield affine(v, 3, 0)
    yield affine(v, 2, 0)
    yield (v >> 18) | (((v ^ HALF) & HALF) << 18)
    # On both copies of the projective line, apply z -> -1/z.
    w = 0
    for j in range(36):
        b, r = divmod(j, 18)
        k = (1-r if r < 2 else 1 + (-pow(r-1, -1, 17)) % 17)
        bit = ((v >> j) & 1) ^ int(r > 1 and r-1 not in squares)
        w |= bit << (18*b + k)
    yield w


def orbit(lines):
    seen = {lines[0]}
    todo = list(seen)
    while todo:
        for w in generators(todo.pop()):
            if w & 1:
                w ^= FULL
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen


def count_bases(graph, pool, need):
    if not need:
        return 1
    if pool.bit_count() < need:
        return 0
    # Color the vertices. Enumerate cliques by the last vertex in color order.
    order = []
    rest = pool
    color = 0
    while rest:
        color += 1
        available = rest
        while available:
            bit = available & -available
            v = bit.bit_length()-1
            available &= ~bit & ~graph[v]
            rest ^= bit
            if color >= need:
                order.append(v)
    count = 0
    for v in reversed(order):
        count += count_bases(graph, pool & graph[v], need-1)
        pool ^= 1 << v
    return count


def main():
    V = list(candidates())
    if orbit(V) != set(V) or len(V) != 408:
        raise ValueError('orbit')
    graph = [sum(1 << j for j, w in enumerate(V) if (v ^ w).bit_count() == 18)
             for v in V]
    n = count_bases(graph, graph[0], 35)
    if n != 24:
        raise ValueError('through one line')
    with open('family.txt', encoding='ascii') as f:
        H = [sum((c == '-') << j for j, c in enumerate(next(f).strip())) for _ in range(36)]
    sets = [frozenset(affine(v, a, b) for v in H) for a in range(1, 17) for b in range(17)]
    if (len(set(sets)) != 272 or len(sets)*36 != n*len(V)
            or set.union(set(), *sets) != set(V)):
        raise ValueError('affine images')
    graph = [sum(1 << j for j, B in enumerate(sets) if A.isdisjoint(B)) for A in sets]
    if clique(graph, graph[0], 8) is not None or clique(graph, graph[0], 7) is None:
        raise ValueError('packing')
    print('Symmetry replay: 408 lines, 24 bases per line, 272 bases, fixed maximum 8')


if __name__ == '__main__':
    main()
