"""Rigorous region decomposition (own argument, see AUDIT.md) + reachability/balance checks."""
from nogo import Board, value
import cgt

def initial_groups(b):
    gid = {}; groups = []
    for p in b.cells:
        if b.cells[p] != '.' and p not in gid:
            col = b.cells[p]; grp = {p}; todo = [p]; libs = set()
            while todo:
                q = todo.pop()
                for n in b.nb[q]:
                    if b.cells[n] == '.': libs.add(n)
                    elif b.cells[n] == col and n not in grp: grp.add(n); todo.append(n)
            for q in grp: gid[q] = len(groups)
            groups.append((col, grp, libs))
    return gid, groups

def regions(b):
    gid, groups = initial_groups(b)
    frozen = set()
    for v in b.vac:
        if any(b.cells[n] == '.' for n in b.nb[v]): continue
        ok = True
        for col in 'XO':
            opp = 'O' if col == 'X' else 'X'
            ngs = {gid[n] for n in b.nb[v]}
            capt = any(groups[g][0] == opp and groups[g][2] == {v} for g in ngs)
            own = set().union(*[groups[g][2] for g in ngs if groups[g][0] == col]) - {v}
            if not (capt or not own): ok = False
        if ok: frozen.add(v)
    permlive = {i for i, (c, g, l) in enumerate(groups) if l & frozen}
    parent = {v: v for v in b.vac if v not in frozen}
    def f(x):
        while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def u(a, c): parent[f(a)] = f(c)
    for v in parent:
        for n in b.nb[v]:
            if n in parent: u(v, n)
    for i, (c, g, l) in enumerate(groups):
        if i in permlive: continue
        l = [x for x in l if x in parent]
        for x in l[1:]: u(l[0], x)
    reg = {}
    for v in parent: reg.setdefault(f(v), []).append(v)
    return frozen, list(reg.values())

def decomposed_value(rows):
    b = Board(rows)
    assert b.legal_position({})
    frozen, regs = regions(b)
    tot = cgt.ZERO; parts = []
    for r in regs:
        g, n = value(b, r)
        parts.append((len(r), cgt.show(g))); tot = cgt.add(tot, g)
    return tot, frozen, parts

def reach_check(rows):
    """Balanced counts; replay alternating X-first history checking every intermediate position legal."""
    b = Board(rows)
    xs = [p for p, v in b.cells.items() if v == 'X']; os_ = [p for p, v in b.cells.items() if v == 'O']
    assert len(xs) == len(os_), (len(xs), len(os_))
    empty = Board(['.' * b.W] * b.H)
    st = {}
    for i in range(len(xs)):
        for col, p in (('X', xs[i]), ('O', os_[i])):
            assert empty.legal_move(st, p, col), (col, p)
            st[p] = col
    return len(xs)
