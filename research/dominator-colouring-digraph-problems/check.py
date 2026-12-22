"""Run with python3 -B check.py and assertions enabled."""
from itertools import combinations, product
from raw import raw, valid, orientations
from tree import solve

assert __debug__


def rows(n, arcs):
    a = [0]*n
    for u, v in arcs:
        a[u] |= 1 << v
    return a


def criterion(n, arcs):
    forced = {v for u, v in arcs if sum(a == u for a, b in arcs) == 1}
    return all(u in forced or v in forced or (u, v) in arcs or (v, u) in arcs
               for u, v in combinations(range(n), 2))


def hit(n, masks):
    return min(S.bit_count() for S in range(1 << n)
               if all(S & m for m in masks if m))


def connected(vertices, edges):
    seen = {next(iter(vertices))}
    while True:
        prev = len(seen)
        for u, v in edges:
            if u in seen or v in seen:
                seen.update((u, v))
        if len(seen) == prev:
            return seen == vertices


def subsets(E):
    for r in range(len(E)+1):
        yield from combinations(E, r)


def support(E):
    return set(v for e in E for v in e)


def all_graphs(n):
    pairs = tuple(combinations(range(n), 2))
    C, U, all_c, all_m = {}, {}, {}, {}
    V = set(range(n))
    full = count = fixed_gap = free_gap = 0
    for E in subsets(pairs):
        adj = rows(n, E + tuple((b, a) for a, b in E))
        iso = hit(n, [adj[u] | adj[v] for u, v in E])
        chi = n+1
        # ordinary chromatic number, independently of direction
        for k in range(1, n+1):
            if any(all(f[u] != f[v] for u, v in E) for f in product(range(k), repeat=n)):
                chi = k
                break
        conn = connected(V, E)
        m = t = n+1
        for A in orientations(E):
            c = raw(n, A)
            assert (c == n) == criterion(n, A)
            full += c == n
            count += 1
            h = hit(n, rows(n, A))
            assert max(chi, h) <= c <= chi + h
            m, t = min(m, c), min(t, h)
            if conn:
                C[A] = c
                fixed_gap = max(fixed_gap, max([1] + [all_c[B] for B in subsets(A) if B in all_c])-c)
            elif E and connected(support(E), E):
                vs = sorted(support(E))
                c = raw(len(vs), [(vs.index(a), vs.index(b)) for a,b in A])
            else:
                continue
            all_c[A] = c
        assert t == iso and max(chi, iso) <= m <= iso + chi
        assert (m == n) == (E == pairs)
        if conn:
            U[E] = m
            free_gap = max(free_gap, max([1]+[all_m[F] for F in subsets(E) if F in all_m])-m)
            all_m[E] = m
        elif E and connected(support(E), E):
            all_m[E] = min(all_c[A] for A in orientations(E))
    assert count == 3**len(pairs)
    assert fixed_gap == max(0, n-3) and free_gap == (n-1)//3
    print('graphs n, orientations, full, connected orientations/graphs, max gaps:',
          n, count, full, len(C), len(U), fixed_gap, free_gap)
    if n <= 4:
        arcs = tuple((a,b) for a in V for b in V if a != b)
        for A in subsets(arcs):
            assert (raw(n, A) == n) == criterion(n, A)
        print('including digons:', 2**len(arcs))


def canon(n, E):
    links = [[] for _ in range(n)]
    for u,v in E:
        links[u].append(v)
        links[v].append(u)
    def encode(u, p):
        return tuple(sorted(encode(v, u) for v in links[u] if v != p))
    return min(encode(root, None) for root in range(n))


def dp(n, A, free):
    cost, arcs, f = solve(n, A, free, root=n-1)
    assert len(set(f)) == cost and valid(n, arcs, f)
    assert set(map(frozenset, arcs)) == set(map(frozenset, A))
    assert free or set(arcs) == set(A)
    return cost


def compress(n, A, free):
    if n <= 2:
        return n, A
    deg = [sum(i in e for e in A) for i in range(n)]
    seen, drop = set(), set()
    # For free orientation, retain the first leaf of each support.
    for u,v in A:
        if min(deg[u], deg[v]) == 1:
            leaf, w = (u,v) if deg[u] == 1 else (v,u)
            key = (w, free or leaf == u)
            if key in seen:
                drop.add(leaf)
            seen.add(key)
    keep = [v for v in range(n) if v not in drop]
    return len(keep), tuple((keep.index(u), keep.index(v)) for u,v in A if u in keep and v in keep)


def trees():
    instances = {(): ()}
    for n, size in enumerate((1,1,1,2,3,6,11,23), 1):
        assert len(instances) == size
        total = cats = 0
        nxt = {}
        for E in instances.values():
            for i in range(n):
                F = E+((i,n),)
                nxt[canon(n+1, F)] = F
            d = [sum(i in e for e in E) for i in range(n)]
            cats += all(sum(i in e and min(d[u],d[v]) > 1 for e in E for u,v in [e]) <= 2 for i in range(n))
            vals = []
            for A in orientations(E):
                c = raw(n, A)
                total += 1
                assert c == dp(n,A,False) == raw(*compress(n,A,False))
                assert c-hit(n, rows(n,A)) in (1,2)
                vals.append(c)
            m = min(vals)
            assert m == dp(n,E,True)
            nn, EE = compress(n,E,True)
            assert m == min(raw(nn,B) for B in orientations(EE))
        print('trees n, shapes, caterpillars, orientations:', n, size, cats, total)
        instances = nxt


if __name__ == '__main__':
    for i in range(1,6):
        all_graphs(i)
    trees()
