"""Reproduce one certificate. The proof does not depend on this search."""
from itertools import product

squares = {i*i % 17 for i in range(1, 17)}


def conference(i, j):
    if i == j:
        return 0
    if i == 0 or j == 0 or (i-j) % 17 in squares:
        return 1
    return -1


def candidates():
    # 0 indexes infinity, 1..17 index residues 0..16.
    C = [[conference(i, j) for j in range(18)] for i in range(18)]
    for tail in product((1, -1), repeat=17):
        x = (1,) + tail
        y = []
        for row in C:
            s = sum(a*b for a, b in zip(row, x)) % 3
            if not s:
                break
            y.append(1 if s == 1 else -1)
        else:
            v = x + tuple(y)
            if v.count(-1) % 2 == 0:
                yield sum((z < 0) << j for j, z in enumerate(v))


def clique(adj, pool, need):
    """Greedily color each pool, then branch in reverse color order."""
    if need == 0:
        return []
    if pool.bit_count() < need:
        return None
    order = []
    rest = pool
    color = 0
    while rest:
        color += 1
        available = rest
        while available:
            bit = available & -available
            i = bit.bit_length()-1
            available &= ~bit & ~adj[i]
            rest ^= bit
            if color >= need:
                order.append(i)
    for i in reversed(order):
        tail = clique(adj, pool & adj[i], need-1)
        if tail is not None:
            return [i] + tail
        pool ^= 1 << i
    return None


def image(v, a, b):
    w = 0
    for j in range(36):
        block, r = divmod(j, 18)
        k = 0 if r == 0 else 1 + (a*(r-1) + b) % 17
        w |= ((v >> j) & 1) << (18*block + k)
    return w


def main():
    V = list(candidates())
    graph = [sum(1 << j for j, w in enumerate(V) if (v ^ w).bit_count() == 18)
             for v in V]
    seed = [V[i] for i in [0] + clique(graph, graph[0], 35)]
    maps = [(a, b) for a in sorted(squares) for b in range(17)]
    orbit = [[image(v, a, b) for v in seed] for a, b in maps]
    graph = [sum(1 << j for j, K in enumerate(orbit) if set(H).isdisjoint(K))
             for H in orbit]
    for i in [0] + clique(graph, graph[0], 7):
        for v in orbit[i]:
            print(''.join('+-'[(v >> j) & 1] for j in range(36)))


if __name__ == '__main__':
    main()
