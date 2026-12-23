"""Exact checks for the remark on minimum semidefinite rank three. Standard library only, one second."""
from fractions import Fraction as F
from itertools import combinations


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)


names, H = {}, set()
for line in open("graph.txt"):
    head, *rest = line.split()
    if head == "names":
        names = dict(r.split("=") for r in rest)
    if head == "edges":
        H |= {frozenset(r.split("-")) for r in rest}
V = list(names)
need(len(V) == 10 and len(H) == 16, "10 vertices, 16 edges")

# 1. The same graph as in Arends 2009, Figure 4.6 (right). The 16 edges as read from the figure
arends = "1-2 1-3 1-4 1-5 2-3 4-5 5-10 3-8 4-9 2-7 7-10 6-7 6-8 6-9 6-10 8-9"
need({frozenset(names[v] for v in e) for e in H} == {frozenset(e.split("-")) for e in arends.split()}, "Arends's graph")
print("H is the right-hand graph of Figure 4.6 in Arends 2009")

# 2. The conditions of the two conjectures
G = {frozenset(p) for p in combinations(V, 2)} - H
nbG = {v: {u for u in V if frozenset((u, v)) in G} for v in V}
nbH = {v: {u for u in V if frozenset((u, v)) in H} for v in V}
need(all(len(nbH[a] & nbH[b]) <= 1 for a, b in combinations(V, 2)), "H has no 4-cycle")


def component(S, v):
    comp, todo = {v}, [v]
    while todo:
        for u in nbG[todo.pop()] & S:
            if u not in comp:
                comp.add(u)
                todo.append(u)
    return comp


need(component(set(V), "u") == set(V), "G connected")
need(len({frozenset(nbG[v] | {v}) for v in V}) == 10, "no duplicate vertices")
print(f"G has 10 vertices and {len(G)} edges, is connected, has no duplicate vertices, and its complement H has no 4-cycle")

# 3. OS(G) from the definition on pp. 413-414 of the paper of 2012
size, layer = 0, {frozenset()}
while layer:
    nxt = set()
    for S in layer:
        for v in set(V) - S:
            T = S | {v}
            comp = component(T, v)
            if any(w not in T and v in nbG[w] and not nbG[w] & (comp - {v}) for w in V):
                nxt.add(T)
    size, layer = size + bool(nxt), nxt
print("OS(G) =", size)
need(size == 3, "OS(G) = 3")

# 4. Ten vectors in dimension 4 that are orthogonal exactly for the edges of H
vec = {"u": (-1, -2, 2, 1), "w": (-1, 0, 0, 1), "x1": (0, -1, 0, -2), "x2": (-3, 2, 1, -1), "x3": (-1, -1, -2, -1),
       "x4": (-1, 4, -1, -1), "x5": (-2, -1, -2, 0), "x6": (2, -2, -1, 0), "x7": (1, 1, 0, 1), "x8": (-1, 2, -2, -1)}
for a, b in combinations(V, 2):
    need((sum(p * q for p, q in zip(vec[a], vec[b])) == 0) == (frozenset((a, b)) in H), f"{a}, {b}")


def rank(rows):
    rows, r = [[F(v) for v in row] for row in rows], 0
    for c in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(r + 1, len(rows)):
            f = rows[i][c] / rows[r][c]
            rows[i] = [p - f * q for p, q in zip(rows[i], rows[r])]
        r += 1
    return r


gram = [[sum(p * q for p, q in zip(vec[a], vec[b])) for b in V] for a in V]
print("Gram matrix of the ten vectors: rank", rank(gram), "and its graph is G")
need(rank(gram) == 4, "rank 4")


# 5. The step t -> t/c of the proof, with exact complex numbers (pairs of fractions)
def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def minus_inverse_conjugate(a):
    n = a[0]**2 + a[1]**2
    return -a[0] / n, -a[1] / n


def dot(a, b):
    """<a, b> = sum of conjugate(a_i) b_i for complex vectors"""
    s = (F(0), F(0))
    for x, y in zip(a, b):
        m = mul((x[0], -x[1]), y)
        s = s[0] + m[0], s[1] + m[1]
    return s


one, zero = (F(1), F(0)), (F(0), F(0))
for c, sn in ((F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))):
    # p = (1,0,0), q = (0,1,0), q' = (0,c,s): unit vectors with <q, q'> = c
    def point(t, plane):
        return (one, t, zero) if plane == "u" else (one, (t[0] * c, t[1] * c), (t[0] * sn, t[1] * sn))
    planes = "uuwwuuww"                      # x1 x2 | x3 x4 | x5 x6 | x7 x8
    t = first = (F(2, 7), F(-3, 4))
    for i in range(8):
        a, b = planes[i], planes[(i + 1) % 8]
        s = minus_inverse_conjugate(t)
        if a != b:
            s = s[0] / c, s[1] / c
        need(dot(point(t, a), point(s, b)) == zero, "the next vector is orthogonal")
        t = s
    need(t == (first[0] / c**4, first[1] / c**4), "after one round t is multiplied by 1/c^4")
print("after one round of the 8-cycle t becomes t/c^4: exact for c = 3/5 and c = 5/13")
print("ALL CHECKS PASS")
