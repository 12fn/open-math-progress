"""Construct certificates for §§5-6 and 9-11. Uses no feature enumeration."""
from itertools import combinations
from math import comb
from recurrence import bits, maximum_matching


def choose(mask, size):
    for group in combinations(bits(mask), size):
        yield sum(1 << v for v in group)


def layer(p, q, i, j):
    return [a | b for a in choose(p, i) for b in choose(q, j)]


def injection(left, neighbors):
    """Find an injection from every left vertex by alternating BFS."""
    owner, image = {}, {}
    for root in left:
        pred = {}
        todo = [root]
        for a in todo:
            for b in neighbors(a):
                if b in pred:
                    continue
                pred[b] = a
                if b not in owner:
                    while True:
                        a = pred[b]
                        owner[b] = a
                        if a == root:
                            image[a] = b
                            break
                        image[a], b = b, image[a]
                    break
                todo.append(owner[b])
            else:
                continue
            break
        else:
            raise AssertionError("No augmenting path")
    assert len(image) == len(owner) == len(left)
    return image


def odd(n, d=None):
    """Pair alternating half-orders, at saturation by default."""
    p = (1 << n)-1
    x = (1 << (2*n+1))-1
    q = x ^ p
    layers = [layer(p, q, j//2, (j+1)//2) for j in range(n+1)]
    width = len(layers[-1])
    if d is None:
        d = width//2
    assert 2 <= 2*d <= width

    def grow(v, j):
        return (v | (1 << i) for i in bits((q if j % 2 else p) & ~v))

    def shrink(v, j):
        return v & (v-1) if j % 2 == 0 else v ^ (1 << next(bits(v & q)))

    def partners(v):
        for i in bits((p if n % 2 else q) & ~v):
            yield x ^ v ^ (1 << i)

    if 2*d == width:
        # The split class is P for n even and N for n odd.
        point = 1 << (n if n % 2 else 0)
        left = [v for v in layers[n] if v & point]
        pairs = injection(left, partners)
        paths = [[w] for a, b in pairs.items() for w in (a, b)]
        k = n
    else:
        k = next(j for j in range(1, n+1) if len(layers[j]) >= 2*d)-1
        labels, graph = [], []

        def node(label):
            labels.append(label)
            graph.append([])
            return len(graph)-1

        def edge(u, v):
            graph[u].append(v)
            graph[v].append(u)

        last = [node(v) for v in layers[k]]
        last.extend(node(None) for _ in range(2*d-len(last)))
        for j in range(k+1, n+1):
            inputs = {}
            for v in layers[j]:
                inputs[v] = node(v)
                edge(inputs[v], node(v))
            for i in last:
                a = labels[i]
                for v in layers[j] if a is None else grow(a, j):
                    edge(i, inputs[v])
            last = [i+1 for i in inputs.values()]
        for i in last:
            for w in partners(labels[i]):
                if i < inputs[w]+1:
                    edge(i, inputs[w]+1)
        mate = maximum_matching(graph)
        assert -1 not in mate
        by_end = {}
        for i in range(2*d):
            path = [labels[i]]
            for j in range(k+1, n+1):
                i = mate[i]+1
                path.append(labels[i])
            if path[0] is None:
                path[0] = shrink(path[1], k+1)
            by_end[i] = path
        paths = [by_end[v] for i in by_end if i < mate[i] for v in (i, mate[i])]

    for j in range(k-1, 0, -1):
        pairs = injection(layers[j], lambda a: grow(a, j+1))
        prev = {b: a for a, b in pairs.items()}
        for path in paths:
            v = path[0]
            path.insert(0, prev.get(v, shrink(v, j+1)))

    def read(path):
        return [i for a, b in zip([0]+path, path) for i in bits(a ^ b)]

    for a, b in zip(paths[::2], paths[1::2]):
        yield read(a) + list(bits(x ^ a[-1] ^ b[-1])) + read(b)[::-1]


def even(n):
    """Saturate the entire (n-1)-level by extending from a largest layer."""
    p = (1 << n)-1
    q = p << n
    layers = [layer(p, q, j, j+1) for j in range(n)]
    peak = (n-1)//2
    paths = [[v] for v in layers[peak]]

    def step(a, up):
        for i in bits(p & (~a if up else a)):
            for j in bits(q & (~a if up else a)):
                yield a ^ (1 << i) ^ (1 << j)

    for sign in (-1, 1):
        for j in range(peak+sign, n if sign > 0 else -1, sign):
            pairs = injection(layers[j], lambda a: step(a, sign < 0))
            by_neighbor = {b: a for a, b in pairs.items()}
            for path in paths:
                v = path[-1] if sign > 0 else path[0]
                w = by_neighbor.get(v, next(step(v, sign > 0)))
                if sign > 0:
                    path.append(w)
                else:
                    path.insert(0, w)
    for path in paths:
        yield ([i for a, b in zip([0]+path, path) for i in bits(a ^ b)]
               + list(bits(p & ~path[-1])))


def rotate(data, i):
    return data[i:]+data[:i]


def interleave(first, second):
    return [x for pair in zip(first, second) for x in pair] + first[len(second):] + second[len(first):]


def sparse_even(n):
    if n == 1:
        yield [1, 0]
        return
    for i in range(1 if n == 3 else n-1):
        pos = [0]+rotate(list(range(1, n)), i)
        neg = rotate(list(range(n, 2*n-1)), i)+[2*n-1]
        yield interleave(neg, pos)


def radius(c):
    return next(r for r in range(2, c+2) if comb(r, 2) >= c)


def mixed(n, d):
    """Return (Q, orders) in the range of §11."""
    assert n >= 8 and 1 <= d <= 2*n-2-radius(n-2)
    gain, c = max([(min(2*d, n+1), 0)] +
                  [(k+min(2*(d-k), n-radius(k)), k)
                   for k in range(1, min(n-2, d)+1)])
    t = d-c
    orders = []
    if c:
        a = n-radius(c)
        z = list(range(n, n+a))
        y = list(range(n+a, 2*n))
        for i, pair in zip(range(c), combinations(y, 2)):
            pos = rotate(list(range(n-2)), i) + [n-2, n-1]
            neg = [2*n] + [w for w in y if w not in pair] + z[2:] + [z[1], z[0], *pair]
            orders.append(interleave(pos, neg))
    else:
        z = list(range(n, 2*n+1))
        a = len(z)
    assert t <= a
    shifts = list(range(1, a, 2)) + list(range(0, a, 2))
    for i in shifts[:t]:
        ends = rotate(z, i)
        neg = ends[:2]+list(range(n+a, 2*n+1))+ends[2:]
        pos = [n-1]+list(range(n-2))+[n-2]
        orders.append(interleave(neg, pos))
    return (2*n-2)*d+gain, orders


def records():
    for n in range(1, 10):
        yield "odd", n, list(odd(n))
    for n in range(1, 10):
        yield "even", n, list(even(n))
    for n in range(2, 6):
        width = comb(n, n//2)*comb(n+1, (n+1)//2)
        for d in range(1, width//2):
            yield "rank", n, list(odd(n, d))
    for n in range(1, 20):
        yield "sparse", n, list(sparse_even(n))
    for n in range(8, 20):
        for d in range(1, 2*n-1-radius(n-2)):
            yield "mixed", n, mixed(n, d)[1]


if __name__ == "__main__":
    alphabet = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
    with open("orders.txt", "w") as out:
        for kind, size, orders in records():
            print(kind, size, *(''.join(alphabet[i] for i in order) for order in orders), file=out)
        assert out.tell() < 5_000_000

