"""Exact dominator colouring on a tree. Vertices 0,...,n-1.
Input (u,v) means u->v unless free=True. Returns cost, arcs and colours.
"""
R, S, M = range(3)
OWNED, OUT, SEES, GROUP = 1, 2, 4, 8


def close(role, flags):
    return bool(flags & OWNED) == (role == M) and (
        not flags & OUT or flags & (SEES | GROUP))


def solve(n, edges, free=False, root=0):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append((b, True))
        adj[b].append((a, False))
    order, parent = [root], {root: -1}
    for a in order:
        for b, _ in adj[a]:
            if b != parent[a]:
                assert b not in parent
                parent[b] = a
                order.append(b)
    assert len(order) == n

    best = n + 1
    for budget in (1, 2):
        tables = {}
        for a in reversed(order):
            table = {(r, 0): (int(r == S), None) for r in (R, S, M)}
            for b, forward in adj[a]:
                if b == parent[a]:
                    continue
                new = {}
                for (r, x), (p, trace) in table.items():
                    for (s, y), (q, sub) in tables[b].items():
                        if budget == 1 and r == s == R:
                            continue
                        for down in ((True, False) if free else (forward,)):
                            head, hf = (s, y) if down else (r, x)
                            for mark in (False, True):
                                if mark and (head != M or hf & OWNED):
                                    continue
                                tail_bits = OUT | (SEES if head == S else 0) | (GROUP if mark else 0)
                                head_bits = OWNED if mark else 0
                                xx = x | (tail_bits if down else head_bits)
                                yy = y | (head_bits if down else tail_bits)
                                if not close(s, yy):
                                    continue
                                cost = p + q + bool(yy & GROUP)
                                if (r, xx) not in new or new[r, xx][0] > cost:
                                    new[r, xx] = cost, (trace, b, s, sub, down, mark)
                del tables[b]
                table = new
            tables[a] = table
        for (r, x), (p, trace) in tables[root].items():
            cost = budget + p + bool(x & GROUP)
            if close(r, x) and cost < best:
                best, winner = cost, (budget, r, trace)

    budget, role, trace = winner
    arcs, owner, roles, parity = [], {}, {root: role}, {root: 0}
    stack = [(root, trace)]
    while stack:
        a, trace = stack.pop()
        while trace is not None:
            trace, b, s, sub, down, mark = trace
            roles[b], parity[b] = s, 1 - parity[a]
            u, v = (a, b) if down else (b, a)
            arcs.append((u, v))
            if mark:
                owner[v] = u
            stack.append((b, sub))
    colours = [(S, v) if roles[v] == S else
               (M, owner[v]) if roles[v] == M else
               (R, parity[v] % budget) for v in range(n)]
    return best, arcs, colours
