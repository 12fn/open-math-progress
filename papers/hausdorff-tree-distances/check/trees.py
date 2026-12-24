"""Leaf-labelled trees as nested tuples: a leaf is any object that is not a tuple. Standard library only."""
import random
from functools import reduce
from itertools import combinations, product

def leaves(t):
    return [x for s in t for x in leaves(s)] if type(t) is tuple else [t]

def caterpillar(xs):
    """(((x1,x2),x3),x4)..."""
    return reduce(lambda s, x: (s, x), xs)

def random_tree(xs):
    xs = list(xs)
    while len(xs) > 1:
        random.shuffle(xs)
        xs.append((xs.pop(), xs.pop()))
    return xs[0]

def substitute(t, f):
    """Replace every leaf x by the tree f(x)."""
    return tuple(substitute(s, f) for s in t) if type(t) is tuple else f(t)

def binary_trees(parts):
    """All rooted binary trees whose leaves are the given different objects, each tree once."""
    parts = list(parts)
    if len(parts) == 1:
        yield parts[0]
        return
    for k in range(len(parts) - 1):
        for c in combinations(range(1, len(parts)), k):
            left = [parts[0]] + [parts[i] for i in c]
            right = [parts[i] for i in range(1, len(parts)) if i not in c]
            yield from product(list(binary_trees(left)), list(binary_trees(right)))

def full_refinements(t):
    """All full refinements of a rooted tree, node by node."""
    if type(t) is not tuple:
        return [t]
    out = []
    for kids in product(*map(full_refinements, t)):
        tag = dict(enumerate(kids))
        out += [substitute(s, tag.get) for s in binary_trees(tag)]
    return out

def lca_depths(t, order):
    """Matrix of the depths of the lowest common ancestors, in the given order of the leaves."""
    pos = {x: i for i, x in enumerate(order)}
    d = [[0] * len(order) for _ in order]
    def walk(s, h):
        if type(s) is not tuple:
            return [pos[s]]
        parts = [walk(c, h + 1) for c in s]
        for P, Q in combinations(parts, 2):
            for x in P:
                for y in Q:
                    d[x][y] = d[y][x] = h
        return [x for P in parts for x in P]
    assert sorted(walk(t, 0)) == list(range(len(order)))
    return d

def pair(d, i, j, k):
    """Which pair is together in the triplet: 0 for ij, 1 for ik, 2 for jk, 3 for unresolved."""
    a, b, c = d[i][j], d[i][k], d[j][k]
    return 0 if a > b else 1 if b > a else 2 if c > a else 3

def triplets(t, order):
    """The topologies of all triplets of a binary tree, as bytes."""
    d = lca_depths(t, order)
    out = bytes(pair(d, *s) for s in combinations(range(len(order)), 3))
    assert 3 not in out
    return out

def differ(a, b):
    """Number of places in which two byte strings over 0,1,2,3 differ."""
    x = int.from_bytes(a, 'big') ^ int.from_bytes(b, 'big')
    return ((x | x >> 1) & int.from_bytes(b'\1' * len(a), 'big')).bit_count()

def distance(s, t):
    order = sorted(leaves(s))
    return differ(triplets(s, order), triplets(t, order))

def grouped(profile, J, X):
    """The grouped trees A and B, and the function M -> B_M. Leaves are pairs written as i*1000+x."""
    copy = lambda t, i: substitute(t, lambda x: 1000 * i + x)
    group = lambda x: substitute(J, lambda i: 1000 * i + x)
    return substitute(J, lambda i: copy(profile[i], i)), tuple(group(x) for x in X), lambda M: substitute(M, group)

def moebius(p):
    """The maps x -> (ax+b)/(cx+d) on 0,...,p-1 and p = infinity, each once, as tuples of images."""
    out = set()
    for a, b, c, d in product(range(p), repeat=4):
        if (a * d - b * c) % p:
            f = lambda u, v: u * pow(v, -1, p) % p if v % p else p
            out.add(tuple(f(a * x + b, c * x + d) for x in range(p)) + (f(a, c),))
    return sorted(out)

def profile_of(p, arcs, z):
    """The list of trees for a digraph: arcs are pairs of labels different from z."""
    out, G = [], moebius(p)
    for g in G:
        h = list(g)
        if g[0] == z and g[1:3] in arcs:
            h[1], h[2] = h[2], h[1]
        out.append(caterpillar(h))
    return out

def score(M, arcs, z, order):
    d = lca_depths(M, order)
    return sum((d[z][u] > d[z][v]) - (d[z][v] > d[z][u]) for u, v in arcs)
